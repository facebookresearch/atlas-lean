/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
public import CSLibExt.Crypto.Framework.ProbabilisticOracleProgram
public import CSLibExt.Privacy.FingerprintingCode
public import Cslib.Foundations.Data.PFunctor.Basic

/-!
# Packages and composition in state-separating proofs

Brzuska, Delignat-Lavaud, Fournet, Kohbrok and Kohlweiss decompose a security game into
*packages*: stateful probabilistic programs that export oracles, call the oracles of other
packages and keep their state to themselves. Packages compose sequentially, in parallel and into
many independent sessions, and the composition laws, which hold up to a renaming of the states,
turn a reduction into a rewriting of the game.

## The model

* An *interface* is a polynomial functor `E : PFunctor`: a query `a : E.A` is the name of an
  oracle together with its argument, and `E.B a` is the type of its answers. CSLib's sum
  `E₁ + E₂` offers the oracles of `E₁` and those of `E₂`, its zero `0` offers none, and
  `Sessions m E` offers `m` copies of the oracles of `E`, indexed by `Fin m`.
* A package `P : Package Smp E I` exports `E` and imports `I`. It has a type of states, an
  initial distribution of the state and, for every query `a` of `E` and state `s`, a program
  `P.code a s` in CSLib's free monad over `WithSample Smp I` (`CSLibExt.Crypto.Framework.Monadic`):
  the program draws from the sampling family `Smp`, calls the oracles of `I`, and returns the
  answer to `a` and the next state. All the packages of one composition share `Smp`.
* `Package.inlineCalls` answers the calls of such a program with the code of a package that
  exports `I`, threading that package's state: Brzuska et al.'s inlining of function calls.

## Main definitions

* `Package`: a package; `Game`: a game, a package with no imports; `Adversary`: an adversary,
  a package that calls the oracles of a game and exports one oracle, `run`, returning a bit.
* `Package.comp`, written `P ◦ Q`: sequential composition, the calls of `P` answered by `Q`.
* `Package.par`, written `P ∥ Q`: parallel composition, the oracles of `P` and of `Q` side by side
  on separate states, with shared imports.
* `Package.sessions m P`: `m` independent sessions of `P` with shared imports, and
  `Package.sessionsIndexed m P`: the same sessions, each calling its own copy of the imports.
* `Package.identity E`: the identity package of the interface `E`.
* `Package.CodeEquiv`, written `P ≡ᶜ Q`: code equivalence, the same code up to a bijection of the
  states.
* `Package.outcome`: the distribution of the bit that a game with the single oracle `run`
  returns; `advantage A G₀ G₁`: the distinguishing advantage of the adversary `A` between the
  games `G₀` and `G₁`.
* `Adversary.ofOracleComp`: an adaptive oracle algorithm as an adversary.

## Main results

* `Package.comp_assoc`: associativity of sequential composition (Lemma 6).
* `Package.par_comm`, `Package.par_assoc`: commutativity and associativity of parallel
  composition, up to the renaming of the exported oracles (Lemma 8).
* `Package.interchange`: sequential composition distributes over parallel composition
  (Lemma 9).
* `Package.identity_comp`, `Package.comp_identity`: the identity rules (Lemma 11).
* `Package.sessionsIndexed_comp`, `Package.identity_sessions`, `Package.sessionsIndexed_par` and
  `Package.sessions_one`: the multi-instance interchange laws (Lemma 27).
* `Package.CodeEquiv.advantage_eq_zero`: code-equivalent games are perfectly indistinguishable,
  every adversary having advantage $0$ between them.

## Implementation notes

* Brzuska et al. name oracles by strings, so that their laws hold up to the bijection of the
  states. Typed interfaces add a renaming of the oracles where two sides of a law export
  different interfaces, by composing one side with an identity package that renames the oracles:
  `Package.idSwap` and `Package.idAssoc` for the commutativity and associativity of parallel
  composition, `Package.idSplit` for the parallel law of sessions, and `Package.idForget`, which
  drops the session index, for `Package.sessions_one` and
  `Package.sessions_codeEquiv_sessionsIndexed`.
* `Package.CodeEquiv` is an equivalence relation (`CodeEquiv.refl`, `CodeEquiv.symm`,
  `CodeEquiv.trans`) and a congruence for sequential and parallel composition and for sessions
  (`CodeEquiv.comp`, `CodeEquiv.par`, `CodeEquiv.sessions`, `CodeEquiv.sessionsIndexed`), so the
  laws can be chained; code-equivalent closed packages with the single oracle `run` have the same
  outcome (`CodeEquiv.outcome_eq`), and code-equivalent adversaries and games have the same
  advantages (`CodeEquiv.advantage_eq`). With `Package.comp_assoc`, this gives Brzuska et al.'s
  reduction lemma (their Lemma 15), $\Pr[1 \leftarrow A \circ (M \circ G)] = \Pr[1 \leftarrow
  (A \circ M) \circ G]$.
* The oracle of a game, `Package.oracle`, is a stateful randomized oracle, as
  `runProbabilisticOracle` runs it. Running a program against the game `P ◦ G` is running the
  code of `P` against the oracle of `G` (`Package.oracle_comp`), and the outcome of `A ◦ G` is
  the run of the code of `A` against `G` (`Package.outcome_comp`). An adversary given by a
  program (`Adversary.ofProgram`) or by an adaptive oracle algorithm (`Adversary.ofOracleComp`)
  has as outcome the run of that program (`Package.outcome_ofProgram`,
  `Package.outcome_ofOracleComp`).
* The laws for `Package.sessions`, whose sessions share the imports, are
  `Package.sessions_comp`, `Package.sessions_par` and `Package.sessions_codeEquiv_sessionsIndexed`.
  The initial states of the sessions are independent draws, `pmfIID` of
  `CSLibExt.Privacy.FingerprintingCode`.
* The operations on packages are `@[implicit_reducible]`, so that the state type of a composite
  unfolds to its pair or tuple of states when a bijection between such state types is applied.

## References

* C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, *State Separation for
  Code-Based Game-Playing Proofs*, Advances in Cryptology – ASIACRYPT 2018, Lecture Notes in
  Computer Science 11274, Springer, 2018, pp. 222–249; definitions and lemmas are numbered as in
  the full version, IACR ePrint 2018/306, dated 5 December 2018, the version read.
-/

@[expose] public section

universe u

/-! ### Simulation -/

-- Facts about the framework's `simulate`, which `CSLibExt.Crypto.Framework.Monadic` defines, in its
-- namespace.
namespace Cslib.Crypto.Framework

section Simulate

variable {Smp : SampleFam.{u}} {P Q : PFunctor.{u, u}} {α : Type*}

-- Simulating a sequenced computation simulates each part.
theorem simulate_bind {β : Type*} (h : (a : P.A) → (WithSample Smp Q).FreeM (P.B a))
    (g : α → (WithSample Smp P).FreeM β) :
    ∀ c : (WithSample Smp P).FreeM α,
      simulate h (c.bind g) = (simulate h c).bind fun x => simulate h (g x)
  | .pure _ => rfl
  | .liftBind (.inl i) k => by
    change (PFunctor.FreeM.liftBind (P := WithSample Smp Q) (Sum.inl i)
        fun b => simulate h ((k b).bind g)) =
      PFunctor.FreeM.liftBind (P := WithSample Smp Q) (Sum.inl i)
        fun b => (simulate h (k b)).bind fun x => simulate h (g x)
    congr 1
    funext b
    exact simulate_bind h g (k b)
  | .liftBind (.inr a) k => by
    change ((h a).bind fun b => simulate h ((k b).bind g)) =
      ((h a).bind fun b => simulate h (k b)).bind fun x => simulate h (g x)
    rw [PFunctor.FreeM.bind_assoc]
    congr 1
    funext b
    exact simulate_bind h g (k b)

-- Simulation commutes with mapping the output.
theorem simulate_map {β : Type*} (h : (a : P.A) → (WithSample Smp Q).FreeM (P.B a))
    (g : α → β) (c : (WithSample Smp P).FreeM α) :
    simulate h (c.map g) = (simulate h c).map g := by
  rw [← PFunctor.FreeM.bind_pure_comp, simulate_bind, ← PFunctor.FreeM.bind_pure_comp]
  rfl

-- Answering every query by the same query changes nothing.
theorem simulate_queryThen_pure :
    ∀ c : (WithSample Smp P).FreeM α, simulate (fun a => queryThen a pure) c = c
  | .pure _ => rfl
  | .liftBind (.inl i) k => by
    change (PFunctor.FreeM.liftBind (P := WithSample Smp P) (Sum.inl i)
        fun b => simulate (fun a => queryThen a pure) (k b)) = _
    congr 1
    funext b
    exact simulate_queryThen_pure (k b)
  | .liftBind (.inr a) k => by
    change (PFunctor.FreeM.liftBind (P := WithSample Smp P) (Sum.inr a)
        fun b => simulate (fun a => queryThen a pure) (k b)) = _
    congr 1
    funext b
    exact simulate_queryThen_pure (k b)

-- Two simulations in a row are one simulation by the simulated subroutines.
theorem simulate_simulate {Q' : PFunctor.{u, u}} (h : (a : P.A) → (WithSample Smp Q).FreeM (P.B a))
    (h' : (a : Q.A) → (WithSample Smp Q').FreeM (Q.B a)) :
    ∀ c : (WithSample Smp P).FreeM α,
      simulate h' (simulate h c) = simulate (fun a => simulate h' (h a)) c
  | .pure _ => rfl
  | .liftBind (.inl i) k => by
    change (PFunctor.FreeM.liftBind (P := WithSample Smp Q') (Sum.inl i)
        fun b => simulate h' (simulate h (k b))) =
      PFunctor.FreeM.liftBind (P := WithSample Smp Q') (Sum.inl i) fun b => simulate _ (k b)
    congr 1
    funext b
    exact simulate_simulate h h' (k b)
  | .liftBind (.inr a) k => by
    change simulate h' ((h a).bind fun b => simulate h (k b)) =
      (simulate h' (h a)).bind fun b => simulate _ (k b)
    rw [simulate_bind]
    congr 1
    funext b
    exact simulate_simulate h h' (k b)

end Simulate

end Cslib.Crypto.Framework

namespace Cslib.Crypto.Framework.SSP

open PFunctor
open CSLibExt.Privacy.Fingerprinting (pmfIID pmfIID_pure pmfIID_map pmfIID_prod)

variable {Smp : SampleFam.{u}}

/-! ### Interfaces -/

-- The interface of `m` sessions of `E`: a query is a session index `i : Fin m` and a query of
-- `E`, answered as in `E`.
abbrev Sessions (m : ℕ) (E : PFunctor.{u, u}) : PFunctor.{u, u} := ⟨Fin m × E.A, fun p => E.B p.2⟩

-- The interface of an adversary: one oracle `run`, without argument, which returns a bit.
abbrev RunSig : PFunctor.{u, u} := ⟨PUnit, fun _ => ULift Bool⟩

/-! ### Packages, games and adversaries -/

/-- **Package of a state-separating proof.** A package with exported interface `E` and imported
interface `I`, over the sampling family `Smp`, has a type `State` of states, an initial
distribution `init` of the state and, for every query `a` of `E` and every state `s`, a program
`code a s` that may draw from the distributions of `Smp` and call the oracles of `I`, and that
returns an answer to `a` and the next state. An interface is a polynomial functor, whose queries
are the oracle names with their arguments and whose type `E.B a` holds the answers to the query
`a`. Programs are well-founded trees, so every run of the code of a query stops after finitely many
draws and calls.

Brzuska et al. define a package as a set of oracle definitions in pseudo-code, taken up to
injective renamings of its state variables, which start from fixed default values: their initial
distribution is a point mass.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Definitions 2, 3 and 4. -/
structure Package (Smp : SampleFam.{u}) (E I : PFunctor.{u, u}) where
  /-- The state of the package. -/
  State : Type u
  /-- The initial distribution of the state. -/
  init : PMF State
  /-- The code of the exported oracles: from state `s`, the query `a` runs `code a s`, which may
  sample and call the imports, and returns the answer and the new state. -/
  code : (a : E.A) → State → (WithSample Smp I).FreeM (E.B a × State)

/-- **Game of a state-separating proof.** A game with exported interface `E` is a closed package:
a package that exports `E` and imports the empty interface `0`, so that its code calls no oracle
and only draws from the sampling family.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Definition 12. -/
abbrev Game (Smp : SampleFam.{u}) (E : PFunctor.{u, u}) : Type (u + 1) := Package Smp E 0

/-- **Adversary of a state-separating proof.** An adversary against games with exported interface
`E` is a package that imports `E` and exports a single oracle, `run`, which takes no argument and
returns a bit.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Definition 12. -/
abbrev Adversary (Smp : SampleFam.{u}) (E : PFunctor.{u, u}) : Type (u + 1) :=
  Package Smp RunSig E

namespace Package

variable {E I J K : PFunctor.{u, u}}

/-! ### Inlining calls -/

-- Run `c` with each call `q` answered by the code `h q t` from the current state `t` of the
-- package that exports `I`, keeping the draws: Brzuska et al.'s inlining of function calls
-- (their Definition 3).
def inlineCalls {τ : Type u} {α : Type*}
    (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ)) :
    (WithSample Smp I).FreeM α → τ → (WithSample Smp J).FreeM (α × τ)
  | .pure x, t => .pure (x, t)
  | .liftBind (.inl i) k, t => .liftBind (.inl i) fun b => inlineCalls h (k b) t
  | .liftBind (.inr q) k, t => (h q t).bind fun p => inlineCalls h (k p.1) p.2

section Inline

variable {τ : Type u} {α β : Type*} (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ))

theorem inlineCalls_pure (x : α) (t : τ) :
    inlineCalls h (.pure x : (WithSample Smp I).FreeM α) t = .pure (x, t) := rfl

theorem inlineCalls_bind (g : α → (WithSample Smp I).FreeM β) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ),
      inlineCalls h (c.bind g) t = (inlineCalls h c t).bind fun p => inlineCalls h (g p.1) p.2
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change FreeM.liftBind (Sum.inl i) (fun b => inlineCalls h ((k b).bind g) t) =
      FreeM.liftBind (Sum.inl i) (fun b => (inlineCalls h (k b) t).bind _)
    congr 1
    funext b
    exact inlineCalls_bind g (k b) t
  | .liftBind (.inr q) k, t => by
    change ((h q t).bind fun p => inlineCalls h ((k p.1).bind g) p.2) =
      ((h q t).bind fun p => inlineCalls h (k p.1) p.2).bind _
    rw [FreeM.bind_assoc]
    congr 1
    funext p
    exact inlineCalls_bind g (k p.1) p.2

theorem inlineCalls_map (f : α → β) (c : (WithSample Smp I).FreeM α) (t : τ) :
    inlineCalls h (c.map f) t = (inlineCalls h c t).map (Prod.map f id) := by
  rw [← FreeM.bind_pure_comp, inlineCalls_bind, ← FreeM.bind_pure_comp]
  rfl

end Inline

-- `FreeM.bind` after `FreeM.map`.
private theorem freeM_map_bind' {P : PFunctor.{u, u}} {α β γ : Type*} (x : P.FreeM α) (g : α → β)
    (f : β → P.FreeM γ) : (x.map g).bind f = x.bind (f ∘ g) := by
  rw [← FreeM.bind_pure_comp, FreeM.bind_assoc]
  rfl

-- Inlining twice is inlining once with the composite handler.
theorem inlineCalls_inlineCalls {τ ρ : Type u} {α : Type*}
    (h₁ : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ))
    (h₂ : (q : J.A) → ρ → (WithSample Smp K).FreeM (J.B q × ρ)) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ) (r : ρ),
      inlineCalls h₂ (inlineCalls h₁ c t) r =
        (inlineCalls (fun q tr => (inlineCalls h₂ (h₁ q tr.1) tr.2).map
          fun p => (p.1.1, p.1.2, p.2)) c (t, r)).map fun p => ((p.1, p.2.1), p.2.2)
  | .pure _, _, _ => rfl
  | .liftBind (.inl i) k, t, r => by
    change (FreeM.liftBind (P := WithSample Smp K) (Sum.inl i)
        fun b => inlineCalls h₂ (inlineCalls h₁ (k b) t) r) =
      FreeM.liftBind (P := WithSample Smp K) (Sum.inl i)
        fun b => (inlineCalls _ (k b) (t, r)).map _
    congr 1
    funext b
    exact inlineCalls_inlineCalls h₁ h₂ (k b) t r
  | .liftBind (.inr q) k, t, r => by
    change inlineCalls h₂ ((h₁ q t).bind fun p => inlineCalls h₁ (k p.1) p.2) r =
      ((((inlineCalls h₂ (h₁ q t) r).map fun p => (p.1.1, p.1.2, p.2)).bind
        fun p => inlineCalls _ (k p.1) p.2)).map _
    rw [inlineCalls_bind, FreeM.map_bind, freeM_map_bind']
    congr 1
    funext p
    exact inlineCalls_inlineCalls h₁ h₂ (k p.1.1) p.1.2 p.2

section Simulate

variable {α β : Type*}

theorem inlineCalls_simulate {τ : Type u} (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q))
    (h : (q : J.A) → τ → (WithSample Smp K).FreeM (J.B q × τ)) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ),
      inlineCalls h (simulate f c) t = inlineCalls (fun q t => inlineCalls h (f q) t) c t
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change (FreeM.liftBind (P := WithSample Smp K) (Sum.inl i)
        fun b => inlineCalls h (simulate f (k b)) t) =
      FreeM.liftBind (P := WithSample Smp K) (Sum.inl i) fun b => inlineCalls _ (k b) t
    congr 1
    funext b
    exact inlineCalls_simulate f h (k b) t
  | .liftBind (.inr q) k, t => by
    change inlineCalls h ((f q).bind fun b => simulate f (k b)) t =
      (inlineCalls h (f q) t).bind fun p => inlineCalls _ (k p.1) p.2
    rw [inlineCalls_bind]
    congr 1
    funext p
    exact inlineCalls_simulate f h (k p.1) p.2

theorem simulate_inlineCalls {τ : Type u} (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ))
    (f : (q : J.A) → (WithSample Smp K).FreeM (J.B q)) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ),
      simulate f (inlineCalls h c t) = inlineCalls (fun q t => simulate f (h q t)) c t
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change (FreeM.liftBind (P := WithSample Smp K) (Sum.inl i)
        fun b => simulate f (inlineCalls h (k b) t)) =
      FreeM.liftBind (P := WithSample Smp K) (Sum.inl i) fun b => inlineCalls _ (k b) t
    congr 1
    funext b
    exact simulate_inlineCalls h f (k b) t
  | .liftBind (.inr q) k, t => by
    change simulate f ((h q t).bind fun p => inlineCalls h (k p.1) p.2) =
      (simulate f (h q t)).bind fun p => inlineCalls _ (k p.1) p.2
    rw [simulate_bind]
    congr 1
    funext p
    exact simulate_inlineCalls h f (k p.1) p.2

-- Inlining a stateless handler is relabelling the calls.
theorem inlineCalls_stateless {τ : Type u} (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q)) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : τ),
      inlineCalls (fun q t => (f q).map fun b => (b, t)) c t = (simulate f c).map fun x => (x, t)
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change (FreeM.liftBind (P := WithSample Smp J) (Sum.inl i)
        fun b => inlineCalls _ (k b) t) =
      FreeM.liftBind (P := WithSample Smp J) (Sum.inl i) fun b => (simulate f (k b)).map _
    congr 1
    funext b
    exact inlineCalls_stateless f (k b) t
  | .liftBind (.inr q) k, t => by
    change (((f q).map fun b => (b, t)).bind fun p => inlineCalls _ (k p.1) p.2) =
      ((f q).bind fun b => simulate f (k b)).map _
    rw [freeM_map_bind', FreeM.map_bind]
    congr 1
    funext b
    exact inlineCalls_stateless f (k b) t

-- A single forwarded call is answered by the handler.
theorem inlineCalls_queryThen_pure {τ : Type u}
    (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ)) (q : I.A) (t : τ) :
    inlineCalls h (queryThen q pure) t = h q t := by
  change ((h q t).bind fun p => FreeM.pure (p.1, p.2)) = h q t
  exact FreeM.bind_pure _

-- Inlining a handler that acts on one component of a larger state.
theorem inlineCalls_lens {τ τ' : Type u} (get : τ' → τ) (set : τ' → τ → τ')
    (get_set : ∀ s x, get (set s x) = x) (set_get : ∀ s, set s (get s) = s)
    (set_set : ∀ s x y, set (set s x) y = set s y)
    (h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ))
    (h' : (q : I.A) → τ' → (WithSample Smp J).FreeM (I.B q × τ'))
    (hh : ∀ q s, h' q s = (h q (get s)).map fun p => (p.1, set s p.2)) :
    ∀ (c : (WithSample Smp I).FreeM α) (s : τ'),
      inlineCalls h' c s = (inlineCalls h c (get s)).map fun p => (p.1, set s p.2)
  | .pure x, s => by
    change FreeM.pure (x, s) = FreeM.pure (x, set s (get s))
    rw [set_get]
  | .liftBind (.inl i) k, s => by
    change (FreeM.liftBind (P := WithSample Smp J) (Sum.inl i)
        fun b => inlineCalls h' (k b) s) =
      FreeM.liftBind (P := WithSample Smp J) (Sum.inl i) fun b => (inlineCalls h (k b) _).map _
    congr 1
    funext b
    exact inlineCalls_lens get set get_set set_get set_set h h' hh (k b) s
  | .liftBind (.inr q) k, s => by
    change ((h' q s).bind fun p => inlineCalls h' (k p.1) p.2) =
      ((h q (get s)).bind fun p => inlineCalls h (k p.1) p.2).map _
    rw [hh, freeM_map_bind', FreeM.map_bind]
    congr 1
    funext p
    simp only [Function.comp_apply]
    rw [inlineCalls_lens get set get_set set_get set_set h h' hh (k p.1), get_set]
    simp only [set_set]

end Simulate

/-! ### Sequential composition and code equivalence -/

/-- **Sequential composition of SSP packages.** For a package `P` with exports `E` and imports `I`
and a package `Q` with exports `I` and imports `J`, the package `P ◦ Q` exports `E` and imports
`J`. Its state is a pair of a state of `P` and a state of `Q`, initially drawn from the initial
distributions of `P` and `Q` independently, and its code for a query `a` runs the code of `P`
for `a`, answering each call of `P` with the code of `Q` for that call from the current state of
`Q`.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Definition 5. -/
@[implicit_reducible] noncomputable def comp (P : Package Smp E I) (Q : Package Smp I J) :
    Package Smp E J where
  State := P.State × Q.State
  init := P.init.bind fun s => Q.init.map fun t => (s, t)
  code a st := (inlineCalls Q.code (P.code a st.1) st.2).map fun p => (p.1.1, p.1.2, p.2)

@[inherit_doc] scoped[Cslib.Crypto.Framework.SSP] infixr:90 " ◦ " => Package.comp

/-- **Code equivalence of SSP packages.** Two packages `P` and `Q` with the same exports and the
same imports are code equivalent, written `P ≡ᶜ Q`, when a bijection `e` from the states of `P`
to those of `Q` maps the initial distribution of `P` to that of `Q`, and maps the code of `P` for
every query `a` from every state `s` to the code of `Q` for `a` from `e s`: the two programs make
the same draws and calls and return the same answers, and their next states correspond by `e`. Any
bijection of the states is allowed.

Brzuska et al.'s code equivalence asks for the same oracle definitions, after inlining, up to an
injective renaming of the state variables; such a renaming is a bijection of the states that maps
the initial state and the code as above, so their code equivalence implies this one.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): the code equivalence
defined after Definition 13. -/
def CodeEquiv (P Q : Package Smp E I) : Prop :=
  ∃ e : P.State ≃ Q.State, P.init.map e = Q.init ∧
    ∀ a s, (P.code a s).map (fun p => (p.1, e p.2)) = Q.code a (e s)

@[inherit_doc] scoped[Cslib.Crypto.Framework.SSP] infix:50 " ≡ᶜ " => Package.CodeEquiv

namespace CodeEquiv

theorem refl (P : Package Smp E I) : CodeEquiv P P :=
  ⟨Equiv.refl _, PMF.map_id _, fun _ _ => FreeM.id_map _⟩

theorem symm {P Q : Package Smp E I} (h : CodeEquiv P Q) : CodeEquiv Q P := by
  obtain ⟨e, hi, hc⟩ := h
  refine ⟨e.symm, ?_, fun a t => ?_⟩
  · rw [← hi, PMF.map_comp, Equiv.symm_comp_self, PMF.map_id]
  · rw [← e.apply_symm_apply t, ← hc, ← FreeM.comp_map, e.apply_symm_apply]
    simp only [Function.comp_def, Equiv.symm_apply_apply]
    exact FreeM.id_map _

theorem trans {P Q R : Package Smp E I} (h₁ : CodeEquiv P Q) (h₂ : CodeEquiv Q R) :
    CodeEquiv P R := by
  obtain ⟨e₁, hi₁, hc₁⟩ := h₁
  obtain ⟨e₂, hi₂, hc₂⟩ := h₂
  refine ⟨e₁.trans e₂, ?_, fun a s => ?_⟩
  · rw [← hi₂, ← hi₁, PMF.map_comp]
    rfl
  · rw [Equiv.trans_apply, ← hc₂, ← hc₁, ← FreeM.comp_map]
    rfl

end CodeEquiv

/-- **Associativity of SSP sequential composition.** For packages `P` with exports `E` and imports
`I`, `Q` with exports `I` and imports `J`, and `R` with exports `J` and imports `K`,
$(P \circ Q) \circ R$ and $P \circ (Q \circ R)$ are code equivalent, through the bijection
$((s, t), r) \mapsto (s, (t, r))$ of their states.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 6. -/
theorem comp_assoc (P : Package Smp E I) (Q : Package Smp I J) (R : Package Smp J K) :
    (P ◦ Q) ◦ R ≡ᶜ P ◦ (Q ◦ R) := by
  refine ⟨Equiv.prodAssoc _ _ _, ?_, ?_⟩
  · simp only [comp, PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  · rintro a ⟨⟨s, t⟩, r⟩
    simp only [comp]
    rw [inlineCalls_map, inlineCalls_inlineCalls]
    simp only [← FreeM.comp_map]
    rfl

/-! ### Identity packages -/

-- `P` with each call `q` replaced by the stateless program `f q`.
@[implicit_reducible] def mapImports (P : Package Smp E I)
    (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q)) :
    Package Smp E J where
  State := P.State
  init := P.init
  code a s := simulate f (P.code a s)

-- The stateless package whose code for the query `a` is the program `f a`.
@[implicit_reducible] noncomputable def stateless
    (f : (a : E.A) → (WithSample Smp I).FreeM (E.B a)) :
    Package Smp E I where
  State := PUnit
  init := PMF.pure PUnit.unit
  code a s := (f a).map fun b => (b, s)

/-- **Identity SSP package.** For an interface `E`, the identity package `identity E` exports and
imports `E`, has a single state, and answers each query by making the same call and returning its
answer.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Definition 10. -/
@[implicit_reducible] noncomputable def identity (E : PFunctor.{u, u}) : Package Smp E E :=
  stateless fun a => queryThen a pure

theorem comp_stateless (P : Package Smp E I) (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q)) :
    CodeEquiv (P.comp (stateless f)) (P.mapImports f) := by
  refine ⟨Equiv.prodPUnit _, ?_, ?_⟩
  · simp only [comp, stateless, mapImports, PMF.pure_map, PMF.map_bind]
    change (P.init.bind fun s => PMF.pure s) = P.init
    exact PMF.bind_pure _
  · rintro a ⟨s, ⟨⟩⟩
    simp only [comp, stateless, mapImports]
    rw [inlineCalls_stateless, ← FreeM.comp_map, ← FreeM.comp_map]
    exact FreeM.id_map _

/-- **Left identity rule for SSP packages.** For every package `P` with exports `E`, the package
`identity E ◦ P`, Brzuska et al.'s $\mathrm{ID}_{\mathrm{out}(P)} \circ P$, is code equivalent to
`P`.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 11. -/
theorem identity_comp (P : Package Smp E I) : identity E ◦ P ≡ᶜ P := by
  refine ⟨Equiv.punitProd _, ?_, ?_⟩
  · simp only [comp, identity, stateless, PMF.pure_bind, PMF.map_comp]
    exact PMF.map_id _
  · rintro a ⟨⟨⟩, s⟩
    simp only [comp, identity, stateless]
    rw [inlineCalls_map, inlineCalls_queryThen_pure, ← FreeM.comp_map, ← FreeM.comp_map]
    exact FreeM.id_map _

/-- **Right identity rule for SSP packages.** For every package `P` with imports `I`, the package
`P ◦ identity I`, Brzuska et al.'s $P \circ \mathrm{ID}_{\mathrm{in}(P)}$, is code equivalent to
`P`.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 11. -/
theorem comp_identity (P : Package Smp E I) : P ◦ identity I ≡ᶜ P := by
  refine (comp_stateless P _).trans ⟨Equiv.refl _, PMF.map_id _, fun a s => ?_⟩
  simp only [mapImports, simulate_queryThen_pure]
  exact FreeM.id_map _

/-! ### Parallel composition -/

section Parallel

variable {E₁ E₂ E₃ I₁ I₂ : PFunctor.{u, u}}

-- Two independent draws commute.
private theorem pmf_bind_map_comm {α β γ : Type*} (p : PMF α) (q : PMF β) (f : α → β → γ) :
    (p.bind fun a => q.map (f a)) = q.bind fun b => p.map fun a => f a b := by
  simp only [← PMF.bind_pure_comp]
  exact PMF.bind_comm p q _

/-- **Parallel composition of SSP packages.** For packages `P` with exports `E₁` and `Q` with
exports `E₂`, both with imports `I`, the package `P ∥ Q` exports the oracles of `E₁` and those of
`E₂`, the interface `E₁ + E₂`, and imports `I`. Its state is a pair of a state of `P` and a state
of `Q`, initially drawn independently, and it answers a query of `E₁` with the code of `P` on the
state of `P` and a query of `E₂` with the code of `Q` on the state of `Q`; both call the same
oracles of `I`.

Brzuska et al. compose packages whose oracle names and state variables are disjoint, and whose
calls may go to different oracles: the composite then calls the union of the two, which here
both packages import.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Definition 7. -/
@[implicit_reducible] noncomputable def par (P : Package Smp E₁ I) (Q : Package Smp E₂ I) :
    Package Smp (E₁ + E₂) I where
  State := P.State × Q.State
  init := P.init.bind fun s => Q.init.map fun t => (s, t)
  code
    | .inl a, st => (P.code a st.1).map fun p => (p.1, p.2, st.2)
    | .inr a, st => (Q.code a st.2).map fun p => (p.1, st.1, p.2)

@[inherit_doc] scoped[Cslib.Crypto.Framework.SSP] infixl:65 " ∥ " => Package.par

-- The identity package that renames the oracles of `E₁ + E₂` into those of `E₂ + E₁`.
@[implicit_reducible] noncomputable def idSwap : Package Smp (E₁ + E₂) (E₂ + E₁) :=
  stateless fun
    | .inl a => queryThen (.inr a) pure
    | .inr a => queryThen (.inl a) pure

-- The identity package that renames the oracles of `(E₁ + E₂) + E₃` into those of
-- `E₁ + (E₂ + E₃)`.
@[implicit_reducible] noncomputable def idAssoc : Package Smp ((E₁ + E₂) + E₃) (E₁ + (E₂ + E₃)) :=
  stateless fun
    | .inl (.inl a) => queryThen (.inl a) pure
    | .inl (.inr a) => queryThen (.inr (.inl a)) pure
    | .inr a => queryThen (.inr (.inr a)) pure

/-- **Commutativity of SSP parallel composition.** For packages `P` with exports `E₁` and `Q` with
exports `E₂`, both with imports `I`, the package `P ∥ Q` is code equivalent to `W ◦ (Q ∥ P)`, where
`W` is the identity package that answers each query of `E₁ + E₂` with the same query of
`E₂ + E₁`.

Brzuska et al. state that $P \mid Q$ and $Q \mid P$ are the same package, their oracles being
named by strings.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 8. -/
theorem par_comm (P : Package Smp E₁ I) (Q : Package Smp E₂ I) :
    P ∥ Q ≡ᶜ idSwap ◦ (Q ∥ P) := by
  refine ⟨Equiv.mk (fun st => (PUnit.unit, st.2, st.1)) (fun x => (x.2.2, x.2.1))
    (fun _ => rfl) (fun _ => rfl), ?_, ?_⟩
  · simp only [par, comp, idSwap, stateless, PMF.pure_bind, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
    exact pmf_bind_map_comm _ _ _
  · rintro (a | a) ⟨s, t⟩ <;>
    · simp only [par, comp, idSwap, stateless]
      rw [inlineCalls_map, inlineCalls_queryThen_pure]
      simp only [← FreeM.comp_map]
      rfl

/-- **Associativity of SSP parallel composition.** For packages `P`, `Q` and `R` with exports `E₁`,
`E₂` and `E₃`, all with imports `I`, the package `(P ∥ Q) ∥ R` is code equivalent to
`W ◦ (P ∥ (Q ∥ R))`, where `W` is the identity package that answers each query of
`(E₁ + E₂) + E₃` with the same query of `E₁ + (E₂ + E₃)`.

Brzuska et al. state that $(P \mid Q) \mid R$ and $P \mid (Q \mid R)$ are the same package, their
oracles being named by strings.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 8. -/
theorem par_assoc (P : Package Smp E₁ I) (Q : Package Smp E₂ I) (R : Package Smp E₃ I) :
    (P ∥ Q) ∥ R ≡ᶜ idAssoc ◦ (P ∥ (Q ∥ R)) := by
  refine ⟨Equiv.mk (fun x => (PUnit.unit, x.1.1, x.1.2, x.2))
    (fun y => ((y.2.1, y.2.2.1), y.2.2.2)) (fun _ => rfl) (fun _ => rfl), ?_, ?_⟩
  · simp only [par, comp, idAssoc, stateless, PMF.pure_bind, PMF.map_bind, PMF.bind_bind,
      PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  · rintro ((a | a) | a) ⟨⟨s, t⟩, r⟩ <;>
    · simp only [par, comp, idAssoc, stateless]
      rw [inlineCalls_map, inlineCalls_queryThen_pure]
      simp only [← FreeM.comp_map]
      rfl

-- The parallel composition of `P` and `R` whose imports are side by side: `P` calls the oracles
-- of `I₁` and `R` those of `I₂`, in `I₁ + I₂`.
noncomputable abbrev parSum (P : Package Smp E₁ I₁) (R : Package Smp E₂ I₂) :
    Package Smp (E₁ + E₂) (I₁ + I₂) :=
  (P.mapImports (J := I₁ + I₂) fun q => queryThen (Sum.inl q) pure).par
    (R.mapImports (J := I₁ + I₂) fun q => queryThen (Sum.inr q) pure)

/-- **Interchange law for SSP packages.** For packages `P` with exports `E₁` and imports `I₁`, `R`
with exports `E₂` and imports `I₂`, `Q` with exports `I₁` and imports `J`, and `S` with exports `I₂`
and imports `J`, the package `(P ◦ Q) ∥ (R ◦ S)` is code equivalent to `P.parSum R ◦ (Q ∥ S)`, where
`P.parSum R` is the parallel composition of `P` and `R` that imports `I₁ + I₂`, `P` calling the
oracles of `I₁` and `R` those of `I₂`.

Brzuska et al. state the law for packages $M_0, M_1, M_0', M_1'$ with disjoint output interfaces
$\mathrm{out}(M_0)$, $\mathrm{out}(M_1)$ and $\mathrm{out}(M_0')$, $\mathrm{out}(M_1')$ under the
conditions $\mathrm{out}(M_0) \subseteq \mathrm{in}(M_0')$ and
$\mathrm{out}(M_1) \subseteq \mathrm{in}(M_1')$, a misprint for
$\mathrm{in}(M_0) \subseteq \mathrm{out}(M_0')$ and $\mathrm{in}(M_1) \subseteq \mathrm{out}(M_1')$,
which the compositions $M_0 \circ M_0'$ and $M_1 \circ M_1'$ need and which hold here.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 9. -/
theorem interchange (P : Package Smp E₁ I₁) (Q : Package Smp I₁ J) (R : Package Smp E₂ I₂)
    (S : Package Smp I₂ J) :
    (P ◦ Q) ∥ (R ◦ S) ≡ᶜ P.parSum R ◦ (Q ∥ S) := by
  refine ⟨Equiv.prodProdProdComm P.State Q.State R.State S.State, ?_, ?_⟩
  · simp only [par, comp, mapImports, PMF.map_bind, PMF.bind_bind, PMF.bind_map,
      PMF.map_comp, Function.comp_def]
    congr 1
    funext sP
    exact PMF.bind_comm _ _ _
  · rintro (a | a) ⟨⟨sP, sQ⟩, sR, sS⟩
    · simp only [par, comp, mapImports]
      rw [inlineCalls_map, inlineCalls_simulate]
      simp only [inlineCalls_queryThen_pure]
      rw [inlineCalls_lens Prod.fst (fun st x => (x, st.2)) (fun _ _ => rfl) (fun _ => rfl)
        (fun _ _ _ => rfl) Q.code _ (fun _ _ => rfl)]
      simp only [← FreeM.comp_map]
      rfl
    · simp only [par, comp, mapImports]
      rw [inlineCalls_map, inlineCalls_simulate]
      simp only [inlineCalls_queryThen_pure]
      rw [inlineCalls_lens Prod.snd (fun st x => (st.1, x)) (fun _ _ => rfl) (fun _ => rfl)
        (fun _ _ _ => rfl) S.code _ (fun _ _ => rfl)]
      simp only [← FreeM.comp_map]
      rfl

end Parallel

/-! ### Multi-instance packages -/

section Sessions

variable {m : ℕ} {E₁ E₂ : PFunctor.{u, u}}

/-- **Multi-instance SSP package.** For a package `P` with exports `E` and imports `I` and a number
`m`, the package `sessions m P` runs `m` independent sessions of `P`, numbered by `Fin m`: its state
is a tuple of `m` states of `P`, drawn independently from the initial distribution of `P`, and it
answers the query `(i, a)` with the code of `P` for `a` on the `i`-th state, which it updates. All
sessions call the same oracles of `I`. This is Brzuska et al.'s
$\prod_{i=1}^m P_{i-}$, the parallel composition of the copies $P_{i-}$ of `P` whose exported
oracle names carry the index `i`, with the sessions numbered from $0$ to $m - 1$ instead of from
$1$ to $m$.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Definitions 25 and 26. -/
@[implicit_reducible] noncomputable def sessions (m : ℕ) (P : Package Smp E I) :
    Package Smp (Sessions m E) I where
  State := Fin m → P.State
  init := pmfIID P.init m
  code p s := (P.code p.2 (s p.1)).map fun r => (r.1, Function.update s p.1 r.2)

/-- **Multi-instance SSP package with indexed imports.** For a package `P` with exports `E` and
imports `I` and a number `m`, the package `sessionsIndexed m P` runs `m` independent sessions of
`P` as `sessions m P` does, except that session `i` calls its own copy of the imports: its call
`q` becomes the query `(i, q)` of `m` sessions of `I`. This is Brzuska et al.'s
$\prod_{i=1}^m P_i$, the parallel composition of the copies $P_i$ of `P` whose exported oracle
names and called oracle names carry the index `i`, with the sessions numbered from $0$ to $m - 1$
instead of from $1$ to $m$.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Definitions 25 and 26. -/
@[implicit_reducible] noncomputable def sessionsIndexed (m : ℕ) (P : Package Smp E I) :
    Package Smp (Sessions m E) (Sessions m I) where
  State := Fin m → P.State
  init := pmfIID P.init m
  code p s := (simulate (fun q => queryThen (p.1, q) pure) (P.code p.2 (s p.1))).map
    fun r => (r.1, Function.update s p.1 r.2)

-- Inlining the calls of session `i` to a multi-instance package acts on its `i`-th state only.
private theorem inlineCalls_sessions {α : Type*} (N : Package Smp I J) (i : Fin m)
    (c : (WithSample Smp I).FreeM α) (s : Fin m → N.State) :
    inlineCalls (fun q t => (sessions m N).code (i, q) t) c s =
      (inlineCalls N.code c (s i)).map fun p => (p.1, Function.update s i p.2) :=
  inlineCalls_lens (τ' := Fin m → N.State) (fun t => t i) (fun t x => Function.update t i x)
    (fun _ _ => Function.update_self ..) (fun _ => Function.update_eq_self ..)
    (fun _ _ _ => Function.update_idem ..) N.code (fun q t => (sessions m N).code (i, q) t)
    (fun _ _ => rfl) c s

private theorem inlineCalls_sessionsIndexed {α : Type*} (N : Package Smp I J) (i : Fin m)
    (c : (WithSample Smp I).FreeM α) (s : Fin m → N.State) :
    inlineCalls (fun q t => (sessionsIndexed m N).code (i, q) t) c s =
      (inlineCalls (fun q x => simulate (fun q' => queryThen (i, q') pure) (N.code q x)) c
        (s i)).map fun p => (p.1, Function.update s i p.2) := by
  refine inlineCalls_lens (τ' := Fin m → N.State) (fun t => t i)
    (fun t x => Function.update t i x) (fun _ _ => Function.update_self ..)
    (fun _ => Function.update_eq_self ..) (fun _ _ _ => Function.update_idem ..) _ _ ?_ c s
  intro q t
  rfl

-- The state bijection `Fin m → σ × τ ≃ (Fin m → σ) × (Fin m → τ)`.
private def unzipEquiv (σ τ : Type u) : (Fin m → σ × τ) ≃ (Fin m → σ) × (Fin m → τ) :=
  Equiv.mk (fun s => (fun i => (s i).1, fun i => (s i).2)) (fun st i => (st.1 i, st.2 i))
    (fun _ => rfl) (fun _ => rfl)

/-- **Multi-instance interchange law for SSP sequential composition.** For a package `M` with
exports `E` and imports `I`, a package `N` with exports `I` and imports `J`, and a number `m`,
$\prod_{i} (M \circ N)_i$ is code equivalent to $\prod_{i} M_i \circ \prod_{i} N_i$:
`sessionsIndexed m (M ◦ N) ≡ᶜ sessionsIndexed m M ◦ sessionsIndexed m N`.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 27, first law. -/
theorem sessionsIndexed_comp (M : Package Smp E I) (N : Package Smp I J) :
    sessionsIndexed m (M ◦ N) ≡ᶜ sessionsIndexed m M ◦ sessionsIndexed m N := by
  refine ⟨unzipEquiv M.State N.State, ?_, ?_⟩
  · change (pmfIID (M.init.bind fun s => N.init.map fun t => (s, t)) m).map _ =
      (pmfIID M.init m).bind fun xs => (pmfIID N.init m).map fun ys => (xs, ys)
    rw [pmfIID_prod, PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  · rintro ⟨i, a⟩ s
    change FreeM.map _ ((simulate _ ((inlineCalls N.code (M.code a (s i).1) (s i).2).map _)).map
      _) = (inlineCalls (sessionsIndexed m N).code ((simulate _ (M.code a (s i).1)).map _)
        (fun j => (s j).2)).map _
    rw [simulate_map, simulate_inlineCalls, inlineCalls_map, inlineCalls_simulate]
    simp only [inlineCalls_queryThen_pure]
    rw [inlineCalls_sessionsIndexed]
    simp only [← FreeM.comp_map]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, unzipEquiv, Equiv.coe_fn_mk,
      Function.apply_update (fun _ => Prod.fst), Function.apply_update (fun _ => Prod.snd), id_eq]

-- The interchange law for the sessions of `M ◦ N` that share the imports of `N`.
theorem sessions_comp (M : Package Smp E I) (N : Package Smp I J) :
    sessions m (M ◦ N) ≡ᶜ sessionsIndexed m M ◦ sessions m N := by
  refine ⟨unzipEquiv M.State N.State, ?_, ?_⟩
  · change (pmfIID (M.init.bind fun s => N.init.map fun t => (s, t)) m).map _ =
      (pmfIID M.init m).bind fun xs => (pmfIID N.init m).map fun ys => (xs, ys)
    rw [pmfIID_prod, PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  · rintro ⟨i, a⟩ s
    change FreeM.map _ (((inlineCalls N.code (M.code a (s i).1) (s i).2).map _).map _) =
      (inlineCalls (sessions m N).code ((simulate _ (M.code a (s i).1)).map _)
        (fun j => (s j).2)).map _
    rw [inlineCalls_map, inlineCalls_simulate]
    simp only [inlineCalls_queryThen_pure]
    rw [inlineCalls_sessions]
    simp only [← FreeM.comp_map]
    congr 1
    funext p
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, unzipEquiv, Equiv.coe_fn_mk,
      Function.apply_update (fun _ => Prod.fst), Function.apply_update (fun _ => Prod.snd), id_eq]

/-- **Multi-instance identity law for SSP packages.** For an interface `E` and a number `m`, the
identity package of `m` sessions of `E` is code equivalent to `m` sessions of the identity package
of `E` with indexed imports. This is Brzuska et al.'s
$\mathrm{ID}_{\mathrm{out}(\prod_i M_i)} \equiv \prod_i (\mathrm{ID}_{\mathrm{out}(M)})_i$ for a
package $M$ whose output interface $\mathrm{out}(M)$ is `E`.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 27, second law. -/
theorem identity_sessions :
    identity (Smp := Smp) (Sessions m E) ≡ᶜ sessionsIndexed m (identity E) := by
  refine ⟨Equiv.mk (fun _ _ => PUnit.unit) (fun _ => PUnit.unit) (fun _ => rfl) (fun _ => rfl),
    ?_, ?_⟩
  · change (PMF.pure PUnit.unit).map _ = pmfIID (PMF.pure PUnit.unit) m
    rw [PMF.pure_map, pmfIID_pure]
    rfl
  · rintro ⟨i, a⟩ ⟨⟩
    rfl

-- The identity package that splits the oracles of `m` sessions of `E₁ + E₂` into those of `m`
-- sessions of `E₁` and `m` sessions of `E₂`.
@[implicit_reducible] noncomputable def idSplit :
    Package Smp (Sessions m (E₁ + E₂)) (Sessions m E₁ + Sessions m E₂) :=
  stateless fun
    | (i, .inl a) => queryThen (.inl (i, a)) pure
    | (i, .inr a) => queryThen (.inr (i, a)) pure

/-- **Multi-instance interchange law for SSP parallel composition.** For packages `M` with exports
`E₁` and `P` with exports `E₂`, both with imports `I`, and a number `m`, the package
`sessionsIndexed m (M ∥ P)` is code equivalent to
`W ◦ (sessionsIndexed m M ∥ sessionsIndexed m P)`, where `W` is the identity package that answers
the query `(i, a)` of `m` sessions of `E₁ + E₂` with the query `(i, a)` of `m` sessions of `E₁`
or of `E₂`, as `a` is a query of `E₁` or of `E₂`.

Brzuska et al. state $\prod_i (M \mid P)_i \equiv \prod_i M_i \mid \prod_i P_i$, their oracles
being named by strings.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 27, third law. -/
theorem sessionsIndexed_par (M : Package Smp E₁ I) (P : Package Smp E₂ I) :
    sessionsIndexed m (M ∥ P) ≡ᶜ idSplit ◦ (sessionsIndexed m M ∥ sessionsIndexed m P) := by
  refine ⟨Equiv.mk (fun s => (PUnit.unit, fun i => (s i).1, fun i => (s i).2))
    (fun x i => (x.2.1 i, x.2.2 i)) (fun _ => rfl) (fun _ => rfl), ?_, ?_⟩
  · change (pmfIID (M.init.bind fun s => P.init.map fun t => (s, t)) m).map _ =
      (PMF.pure PUnit.unit).bind fun u =>
        ((pmfIID M.init m).bind fun xs => (pmfIID P.init m).map fun ys => (xs, ys)).map
          fun st => (u, st)
    rw [pmfIID_prod, PMF.pure_bind, PMF.map_bind, PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  · rintro ⟨i, a | a⟩ s
    · change FreeM.map _ ((simulate _ ((M.code a (s i).1).map _)).map _) =
        (inlineCalls ((sessionsIndexed m M).par (sessionsIndexed m P)).code
          ((queryThen (Sum.inl (i, a)) pure).map _) _).map _
      rw [inlineCalls_map, inlineCalls_queryThen_pure, simulate_map]
      change FreeM.map _ ((FreeM.map _ (simulate _ (M.code a (s i).1))).map _) =
        FreeM.map _ (FreeM.map _ ((FreeM.map _ (simulate _ (M.code a (s i).1))).map _))
      simp only [← FreeM.comp_map]
      congr 1
      funext p
      simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd,
        Function.apply_update (fun _ => Prod.fst), Function.apply_update (fun _ => Prod.snd), id_eq,
        Function.update_eq_self]
    · change FreeM.map _ ((simulate _ ((P.code a (s i).2).map _)).map _) =
        (inlineCalls ((sessionsIndexed m M).par (sessionsIndexed m P)).code
          ((queryThen (Sum.inr (i, a)) pure).map _) _).map _
      rw [inlineCalls_map, inlineCalls_queryThen_pure, simulate_map]
      change FreeM.map _ ((FreeM.map _ (simulate _ (P.code a (s i).2))).map _) =
        FreeM.map _ (FreeM.map _ ((FreeM.map _ (simulate _ (P.code a (s i).2))).map _))
      simp only [← FreeM.comp_map]
      congr 1
      funext p
      simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd,
        Function.apply_update (fun _ => Prod.fst), Function.apply_update (fun _ => Prod.snd), id_eq,
        Function.update_eq_self]

-- The interchange law for the sessions of `M ∥ P` that share the imports.
theorem sessions_par (M : Package Smp E₁ I) (P : Package Smp E₂ I) :
    sessions m (M ∥ P) ≡ᶜ idSplit ◦ (sessions m M ∥ sessions m P) := by
  refine ⟨Equiv.mk (fun s => (PUnit.unit, fun i => (s i).1, fun i => (s i).2))
    (fun x i => (x.2.1 i, x.2.2 i)) (fun _ => rfl) (fun _ => rfl), ?_, ?_⟩
  · change (pmfIID (M.init.bind fun s => P.init.map fun t => (s, t)) m).map _ =
      (PMF.pure PUnit.unit).bind fun u =>
        ((pmfIID M.init m).bind fun xs => (pmfIID P.init m).map fun ys => (xs, ys)).map
          fun st => (u, st)
    rw [pmfIID_prod, PMF.pure_bind, PMF.map_bind, PMF.map_bind]
    simp only [PMF.map_comp]
    rfl
  · rintro ⟨i, a | a⟩ s
    · change FreeM.map _ (((M.code a (s i).1).map _).map _) =
        (inlineCalls ((sessions m M).par (sessions m P)).code
          ((queryThen (Sum.inl (i, a)) pure).map _) _).map _
      rw [inlineCalls_map, inlineCalls_queryThen_pure]
      change FreeM.map _ ((FreeM.map _ (M.code a (s i).1)).map _) =
        FreeM.map _ (FreeM.map _ ((FreeM.map _ (M.code a (s i).1)).map _))
      simp only [← FreeM.comp_map]
      congr 1
      funext p
      simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd,
        Function.apply_update (fun _ => Prod.fst), Function.apply_update (fun _ => Prod.snd), id_eq,
        Function.update_eq_self]
    · change FreeM.map _ (((P.code a (s i).2).map _).map _) =
        (inlineCalls ((sessions m M).par (sessions m P)).code
          ((queryThen (Sum.inr (i, a)) pure).map _) _).map _
      rw [inlineCalls_map, inlineCalls_queryThen_pure]
      change FreeM.map _ ((FreeM.map _ (P.code a (s i).2)).map _) =
        FreeM.map _ (FreeM.map _ ((FreeM.map _ (P.code a (s i).2)).map _))
      simp only [← FreeM.comp_map]
      congr 1
      funext p
      simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.map_fst, Prod.map_snd,
        Function.apply_update (fun _ => Prod.fst), Function.apply_update (fun _ => Prod.snd), id_eq,
        Function.update_eq_self]

-- The identity package that forgets the session index of `m` sessions of `E`.
@[implicit_reducible] noncomputable def idForget : Package Smp (Sessions m E) E :=
  stateless fun p => queryThen p.2 pure

/-- **A single SSP session is a renamed package.** For a package `P` with exports `E`, the package
`sessions 1 P`, whose oracles are those of `P` with the index `0`, is code equivalent to `W ◦ P`,
where `W` is the identity package that answers the query `(0, a)` with the query `a`.

Brzuska et al. state $M_{i-} \equiv \mathrm{ID}_{\mathrm{out}(M), i-} \circ M$ for every index
$i$; here the index is $0$, the only one of a single session.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Lemma 27, fourth law. -/
theorem sessions_one (P : Package Smp E I) :
    sessions 1 P ≡ᶜ idForget (m := 1) ◦ P := by
  refine ⟨Equiv.mk (fun s => (PUnit.unit, s 0)) (fun x _ => x.2) (fun s => ?_) (fun _ => rfl),
    ?_, ?_⟩
  · funext i
    rw [Subsingleton.elim i 0]
  · change (pmfIID P.init 1).map _ = (PMF.pure PUnit.unit).bind fun u => P.init.map fun t => (u, t)
    rw [PMF.pure_bind]
    change (P.init.bind fun a => (PMF.pure Fin.elim0).map
      (Fin.cons (n := 0) (α := fun _ => P.State) a)).map _ = _
    simp only [PMF.pure_map, PMF.map_bind]
    rw [← PMF.bind_pure_comp]
    rfl
  · rintro ⟨i, a⟩ s
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change FreeM.map _ ((P.code a (s 0)).map _) =
      (inlineCalls P.code ((queryThen a pure).map _) (s 0)).map _
    rw [inlineCalls_map, inlineCalls_queryThen_pure]
    simp only [← FreeM.comp_map]
    congr 1

-- Sessions that share the imports are sessions with indexed imports that forget the index:
-- Brzuska et al.'s two multi-instance operators of their Definition 26.
theorem sessions_codeEquiv_sessionsIndexed (P : Package Smp E I) :
    sessions m P ≡ᶜ sessionsIndexed m P ◦ idForget := by
  refine CodeEquiv.symm ((comp_stateless _ _).trans ⟨Equiv.refl _, PMF.map_id _, ?_⟩)
  rintro ⟨i, a⟩ s
  change FreeM.map _ (simulate _ ((simulate _ (P.code a (s i))).map _)) =
    (P.code a (s i)).map _
  rw [simulate_map, simulate_simulate]
  have : (fun q => simulate (fun p : (Sessions m I).A => queryThen (P := I) (Smp := Smp) p.2 pure)
      (queryThen (P := Sessions m I) (Smp := Smp) (i, q) pure)) = fun q => queryThen q pure := by
    funext q
    exact FreeM.bind_pure _
  rw [this, simulate_queryThen_pure, ← FreeM.comp_map]
  rfl

end Sessions

/-! ### Code equivalence is a congruence -/

namespace CodeEquiv

-- Inlining a code-equivalent handler.
theorem inlineCalls_congr {τ τ' : Type u} {α : Type*}
    {h : (q : I.A) → τ → (WithSample Smp J).FreeM (I.B q × τ)}
    {h' : (q : I.A) → τ' → (WithSample Smp J).FreeM (I.B q × τ')} (e : τ ≃ τ')
    (he : ∀ q t, (h q t).map (fun p => (p.1, e p.2)) = h' q (e t))
    (c : (WithSample Smp I).FreeM α) (t : τ) :
    inlineCalls h' c (e t) = (inlineCalls h c t).map fun p => (p.1, e p.2) := by
  have := inlineCalls_lens e.symm (fun _ x => e x) (fun _ x => e.symm_apply_apply x)
    (fun s => e.apply_symm_apply s) (fun _ _ _ => rfl) h h'
    (fun q s => by rw [← e.apply_symm_apply s, ← he, e.symm_apply_apply]) c (e t)
  rw [this, e.symm_apply_apply]

theorem comp_left {P P' : Package Smp E I} (hP : CodeEquiv P P') (Q : Package Smp I J) :
    CodeEquiv (P.comp Q) (P'.comp Q) := by
  obtain ⟨e, hi, hc⟩ := hP
  refine ⟨e.prodCongr (Equiv.refl _), ?_, ?_⟩
  · simp only [comp, ← hi, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  · rintro a ⟨s, t⟩
    change FreeM.map _ ((inlineCalls Q.code (P.code a s) t).map _) =
      (inlineCalls Q.code (P'.code a (e s)) t).map _
    rw [← hc, inlineCalls_map]
    simp only [← FreeM.comp_map]
    rfl

theorem comp_right (P : Package Smp E I) {Q Q' : Package Smp I J} (hQ : CodeEquiv Q Q') :
    CodeEquiv (P.comp Q) (P.comp Q') := by
  obtain ⟨e, hi, hc⟩ := hQ
  refine ⟨(Equiv.refl _).prodCongr e, ?_, ?_⟩
  · simp only [comp, ← hi, PMF.map_bind, PMF.map_comp, Function.comp_def]
    rfl
  · rintro a ⟨s, t⟩
    change FreeM.map _ ((inlineCalls Q.code (P.code a s) t).map _) =
      (inlineCalls Q'.code (P.code a s) (e t)).map _
    rw [inlineCalls_congr e hc]
    simp only [← FreeM.comp_map]
    rfl

theorem comp {P P' : Package Smp E I} {Q Q' : Package Smp I J} (hP : CodeEquiv P P')
    (hQ : CodeEquiv Q Q') : CodeEquiv (P.comp Q) (P'.comp Q') :=
  (hP.comp_left Q).trans (comp_right P' hQ)

theorem par {E₁ E₂ : PFunctor.{u, u}} {P P' : Package Smp E₁ I} {Q Q' : Package Smp E₂ I}
    (hP : CodeEquiv P P') (hQ : CodeEquiv Q Q') : CodeEquiv (P.par Q) (P'.par Q') := by
  obtain ⟨e, hi, hc⟩ := hP
  obtain ⟨e', hi', hc'⟩ := hQ
  refine ⟨e.prodCongr e', ?_, ?_⟩
  · simp only [Package.par, ← hi, ← hi', PMF.map_bind, PMF.bind_map, PMF.map_comp,
      Function.comp_def]
    rfl
  · rintro (a | a) ⟨s, t⟩
    · change FreeM.map _ ((P.code a s).map _) = (P'.code a (e s)).map _
      rw [← hc]
      simp only [← FreeM.comp_map]
      rfl
    · change FreeM.map _ ((Q.code a t).map _) = (Q'.code a (e' t)).map _
      rw [← hc']
      simp only [← FreeM.comp_map]
      rfl

theorem sessions {P P' : Package Smp E I} (hP : CodeEquiv P P') (m : ℕ) :
    CodeEquiv (Package.sessions m P) (Package.sessions m P') := by
  obtain ⟨e, hi, hc⟩ := hP
  refine ⟨Equiv.mk (fun s i => e (s i)) (fun s i => e.symm (s i))
    (fun s => funext fun i => e.symm_apply_apply (s i))
    (fun s => funext fun i => e.apply_symm_apply (s i)), ?_, ?_⟩
  · change (pmfIID P.init m).map _ = pmfIID P'.init m
    rw [← hi, pmfIID_map]
    rfl
  · rintro ⟨i, a⟩ s
    change FreeM.map _ ((P.code a (s i)).map _) = (P'.code a (e (s i))).map _
    rw [← hc]
    simp only [← FreeM.comp_map]
    congr 1
    funext p
    simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]

theorem sessionsIndexed {P P' : Package Smp E I} (hP : CodeEquiv P P') (m : ℕ) :
    CodeEquiv (Package.sessionsIndexed m P) (Package.sessionsIndexed m P') := by
  obtain ⟨e, hi, hc⟩ := hP
  refine ⟨Equiv.mk (fun s i => e (s i)) (fun s i => e.symm (s i))
    (fun s => funext fun i => e.symm_apply_apply (s i))
    (fun s => funext fun i => e.apply_symm_apply (s i)), ?_, ?_⟩
  · change (pmfIID P.init m).map _ = pmfIID P'.init m
    rw [← hi, pmfIID_map]
    rfl
  · rintro ⟨i, a⟩ s
    change FreeM.map _ ((simulate _ (P.code a (s i))).map _) =
      (simulate _ (P'.code a (e (s i)))).map _
    rw [← hc, simulate_map]
    simp only [← FreeM.comp_map]
    congr 1
    funext p
    simp only [Function.comp_apply, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    funext j
    by_cases h : j = i
    · subst h
      simp
    · simp [h]

theorem mapImports {P P' : Package Smp E I} (hP : CodeEquiv P P')
    (f : (q : I.A) → (WithSample Smp J).FreeM (I.B q)) :
    CodeEquiv (P.mapImports f) (P'.mapImports f) := by
  obtain ⟨e, hi, hc⟩ := hP
  refine ⟨e, hi, fun a s => ?_⟩
  change FreeM.map _ (simulate f (P.code a s)) = simulate f (P'.code a (e s))
  rw [← hc, simulate_map]
  rfl

theorem parSum {E₁ E₂ I₁ I₂ : PFunctor.{u, u}} {P P' : Package Smp E₁ I₁}
    {R R' : Package Smp E₂ I₂} (hP : CodeEquiv P P') (hR : CodeEquiv R R') :
    CodeEquiv (P.parSum R) (P'.parSum R') :=
  (hP.mapImports _).par (hR.mapImports _)

end CodeEquiv

/-! ### Games, their oracles and their outcomes -/

-- `FreeM.evalPMF` commutes with `FreeM.map` (the universe-polymorphic form of
-- `FreeM.evalPMF_map`).
private theorem evalPMF_freeMMap {P : PFunctor.{u, u}} {α β : Type*} (O : (a : P.A) → PMF (P.B a))
    (f : α → β) (c : P.FreeM α) : FreeM.evalPMF O (c.map f) = (FreeM.evalPMF O c).map f := by
  rw [← PFunctor.FreeM.bind_pure_comp, FreeM.evalPMF_freeMBind]
  rfl

-- The oracle of a game: from the state `s`, the query `a` returns a random answer and a random
-- next state, with the law of the code of the game for `a` from `s`.
noncomputable def oracle (G : Game Smp E) (s : G.State) (a : E.A) : PMF (E.B a × G.State) :=
  FreeM.evalPMF (withSampleOracle Smp fun q => PEmpty.elim q) (G.code a s)

theorem evalPMF_inlineCalls {α : Type*} (G : Game Smp I) :
    ∀ (c : (WithSample Smp I).FreeM α) (t : G.State),
      FreeM.evalPMF (withSampleOracle Smp fun q => PEmpty.elim q) (inlineCalls G.code c t) =
        runProbabilisticOracle G.oracle c t
  | .pure _, _ => rfl
  | .liftBind (.inl i) k, t => by
    change ((Smp.dist i).bind fun b => FreeM.evalPMF _ (inlineCalls G.code (k b) t)) =
      (Smp.dist i).bind fun b => runProbabilisticOracle G.oracle (k b) t
    congr 1
    funext b
    exact evalPMF_inlineCalls G (k b) t
  | .liftBind (.inr q) k, t => by
    change FreeM.evalPMF _ ((G.code q t).bind fun p => inlineCalls G.code (k p.1) p.2) =
      (G.oracle t q).bind fun p => runProbabilisticOracle G.oracle (k p.1) p.2
    rw [FreeM.evalPMF_freeMBind]
    congr 1
    funext p
    exact evalPMF_inlineCalls G (k p.1) p.2

-- The oracle of `P ◦ G` runs the code of `P` against the oracle of the game `G`.
theorem oracle_comp (P : Package Smp E I) (G : Game Smp I) (s : P.State) (t : G.State)
    (a : E.A) : (P.comp G).oracle (s, t) a =
      (runProbabilisticOracle G.oracle (P.code a s) t).map fun p => (p.1.1, p.1.2, p.2) := by
  simp only [oracle, comp]
  rw [evalPMF_freeMMap, evalPMF_inlineCalls]

-- The oracle of the parallel composition of two games, on a query of the first one.
theorem oracle_par_inl {E₁ E₂ : PFunctor.{u, u}} (P : Game Smp E₁) (Q : Game Smp E₂)
    (s : P.State) (t : Q.State) (a : E₁.A) :
    (P ∥ Q).oracle (s, t) (.inl a) = (P.oracle s a).map fun p => (p.1, p.2, t) :=
  evalPMF_freeMMap _ _ _

-- The oracle of the parallel composition of two games, on a query of the second one.
theorem oracle_par_inr {E₁ E₂ : PFunctor.{u, u}} (P : Game Smp E₁) (Q : Game Smp E₂)
    (s : P.State) (t : Q.State) (a : E₂.A) :
    (P ∥ Q).oracle (s, t) (.inr a) = (Q.oracle t a).map fun p => (p.1, s, p.2) :=
  evalPMF_freeMMap _ _ _

-- The oracle of `m` sessions of a game answers the query `(i, a)` with session `i`.
theorem oracle_sessions {m : ℕ} (P : Game Smp E) (s : Fin m → P.State) (i : Fin m) (a : E.A) :
    (sessions m P).oracle s (i, a) =
      (P.oracle (s i) a).map fun p => (p.1, Function.update s i p.2) :=
  evalPMF_freeMMap _ _ _

/-- **Outcome of an SSP game with one bit-valued oracle.** For a game `R` whose only oracle is
`run`, its outcome is the distribution of the bit that one call of `run` returns from an initial
state of `R`; its probability of `true` is Brzuska et al.'s $\Pr[1 \leftarrow R]$.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Section 2.3. -/
noncomputable def outcome (R : Game Smp RunSig) : PMF Bool :=
  R.init.bind fun s => (R.oracle s PUnit.unit).map fun p => p.1.down

-- The outcome of `A ◦ G` is the run of the code of `A` against the oracle of `G`.
theorem outcome_comp (A : Adversary Smp E) (G : Game Smp E) :
    (A.comp G).outcome = A.init.bind fun s => G.init.bind fun t =>
      (runProbabilisticOracle G.oracle (A.code PUnit.unit s) t).map fun p => p.1.1.down := by
  rw [outcome, show (A.comp G).init = A.init.bind fun s => G.init.map fun t => (s, t) from rfl,
    PMF.bind_bind]
  congr 1
  funext s
  rw [PMF.bind_map]
  congr 1
  funext t
  rw [Function.comp_apply, oracle_comp, PMF.map_comp]
  rfl

namespace CodeEquiv

theorem oracle_eq {G G' : Game Smp E} (h : CodeEquiv G G') :
    ∃ e : G.State ≃ G'.State, G.init.map e = G'.init ∧
      ∀ s a, (G.oracle s a).map (fun p => (p.1, e p.2)) = G'.oracle (e s) a := by
  obtain ⟨e, hi, hc⟩ := h
  exact ⟨e, hi, fun s a => by rw [oracle, oracle, ← hc, evalPMF_freeMMap]⟩

-- Code-equivalent closed packages with the single oracle `run` have the same outcome.
theorem outcome_eq {R R' : Game Smp RunSig} (h : R ≡ᶜ R') : R.outcome = R'.outcome := by
  obtain ⟨e, hi, ho⟩ := h.oracle_eq
  simp only [outcome, ← hi, PMF.bind_map, Function.comp_def, ← ho, PMF.map_comp]

end CodeEquiv

end Package

/-! ### Advantage -/

/-- **Advantage of an SSP adversary.** For an adversary `A` against games with exported interface
`E`, and games `G₀` and `G₁` with exported interface `E`, the advantage of `A` in distinguishing
`G₀` from `G₁` is $|\Pr[1 \leftarrow A \circ G_0] - \Pr[1 \leftarrow A \circ G_1]|$: the
distinguishing advantage between the outcomes of `A ◦ G₀` and `A ◦ G₁`.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): Definition 13. -/
noncomputable def advantage {E : PFunctor.{u, u}} (A : Adversary Smp E) (G₀ G₁ : Game Smp E) : ℝ :=
  Cslib.Crypto.Framework.advantage (A.comp G₀).outcome (A.comp G₁).outcome

-- Code-equivalent adversaries and games have the same advantage.
theorem Package.CodeEquiv.advantage_eq {E : PFunctor.{u, u}} {A A' : Adversary Smp E}
    {G₀ G₀' G₁ G₁' : Game Smp E} (hA : CodeEquiv A A') (h₀ : CodeEquiv G₀ G₀')
    (h₁ : CodeEquiv G₁ G₁') : advantage A G₀ G₁ = advantage A' G₀' G₁' := by
  rw [advantage, advantage, (hA.comp h₀).outcome_eq, (hA.comp h₁).outcome_eq]

/-- **Code-equivalent SSP games are perfectly indistinguishable.** For games `G₀` and `G₁` with the
same exported interface `E`, if `G₀ ≡ᶜ G₁` then every adversary `A` against games with exported
interface `E` has advantage $0$ in distinguishing `G₀` from `G₁`.

Source: C. Brzuska, A. Delignat-Lavaud, C. Fournet, K. Kohbrok and M. Kohlweiss, "State Separation
for Code-Based Game-Playing Proofs", ASIACRYPT 2018, LNCS 11274, pp. 222–249, numbering of the full
version, IACR ePrint 2018/306, dated 5 December 2018 (the version read): the remark after
Definition 13, that code-equivalent games are perfectly indistinguishable. -/
theorem Package.CodeEquiv.advantage_eq_zero {E : PFunctor.{u, u}} (A : Adversary Smp E)
    {G₀ G₁ : Game Smp E} (h : G₀ ≡ᶜ G₁) : advantage A G₀ G₁ = 0 := by
  rw [(Package.CodeEquiv.refl A).advantage_eq h (Package.CodeEquiv.refl G₁), advantage,
    Cslib.Crypto.Framework.advantage_self]

/-! ### Adversaries given by programs -/

-- The adversary whose `run` runs the program `c`; it has a single state.
noncomputable def Adversary.ofProgram {E : PFunctor.{u, u}} (c : (WithSample Smp E).FreeM Bool) :
    Adversary Smp E :=
  Package.stateless fun _ => c.map ULift.up

/-- **SSP adversary of an adaptive oracle algorithm.** For types `X` and `Y`, an adaptive oracle
algorithm `c` with one oracle, queries in `X`, answers in `Y` and a bit as output is the adversary
against games with that oracle whose `run` runs `c`, each query of `c` becoming a call of the
game; the adversary has a single state and draws nothing.

Source: derived here; the adversaries are those of C. Brzuska, A. Delignat-Lavaud, C. Fournet, K.
Kohbrok and M. Kohlweiss, "State Separation for Code-Based Game-Playing Proofs", ASIACRYPT 2018,
LNCS 11274, pp. 222–249, numbering of the full version, IACR ePrint 2018/306, dated 5 December 2018
(the version read): Definition 12. -/
noncomputable def Adversary.ofOracleComp {X Y : Type u} (c : OracleComp X Y Bool) :
    Adversary Smp (OracleSig X Y) :=
  Adversary.ofProgram (embed c)

namespace Package

variable {E : PFunctor.{u, u}}

-- The outcome of an adversary given by a program is the run of the program.
theorem outcome_ofProgram (c : (WithSample Smp E).FreeM Bool) (G : Game Smp E) :
    ((Adversary.ofProgram c).comp G).outcome =
      G.init.bind fun t => (runProbabilisticOracle G.oracle c t).map Prod.fst := by
  rw [outcome_comp]
  change ((PMF.pure PUnit.unit).bind fun s => G.init.bind fun t =>
    (runProbabilisticOracle G.oracle ((c.map ULift.up).map fun b => (b, s)) t).map
      fun p => p.1.1.down) = _
  rw [PMF.pure_bind]
  congr 1
  funext t
  rw [runProbabilisticOracle_map, runProbabilisticOracle_map, PMF.map_comp,
    PMF.map_comp]
  rfl

-- The outcome of an adversary given by an adaptive oracle algorithm is its lazy run.
theorem outcome_ofOracleComp {X Y : Type u} (c : OracleComp X Y Bool)
    (G : Game Smp (OracleSig X Y)) :
    ((Adversary.ofOracleComp c).comp G).outcome =
      G.init.bind fun t => (LazySampling.runState G.oracle c t).map Prod.fst := by
  rw [Adversary.ofOracleComp, outcome_ofProgram]
  simp only [runProbabilisticOracle_embed]

end Package

end Cslib.Crypto.Framework.SSP

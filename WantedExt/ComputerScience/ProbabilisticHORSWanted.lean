/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Languages.LambdaCalculus.DeBruijn.Stlc.Syntax
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Probabilistic higher-order recursion schemes

A probabilistic higher-order recursion scheme (pHORS) is a finite set of simply typed
rewrite rules, one per non-terminal, each choosing between two right-hand sides with a
fixed rational probability. Its termination probability is the probability that rewriting
from the start symbol reaches the terminating constant.

The kinds are `κ ::= o ∣ κ₁ → κ₂`, with `order o = 0` and
`order (κ₁ → κ₂) = max (order κ₁ + 1) (order κ₂)`. Applicative terms are
`t ::= e ∣ Ω ∣ x ∣ t₁ t₂`, where the constants `e` (termination) and `Ω` (divergence)
have kind `o`, typed by the usual simple type system.

A scheme `G = (N, R, S)` consists of a map `N` from a finite set of non-terminals to
kinds, a rule `F x₁ ⋯ xₖ = tL ⊕ₚ tR` for each non-terminal `F` with
`N(F) = κ₁ → ⋯ → κₖ → o` (with `p ∈ [0, 1]` rational and `tL, tR` applicative terms
of kind `o` under `N, x₁ : κ₁, …, xₖ : κₖ`), and a start symbol `S` with
`N(S) = o`. The order of `G` is the largest order of the kinds of its non-terminals.

Rewriting replaces the head `F t₁ ⋯ tₖ` by the corresponding substitution instance of
`tL` with probability `p` and of `tR` with probability `1 - p`. For a word
`π ∈ {L, R}⋆` of choices, `P(G, π)` is the product of the probabilities along the
rewriting sequence from `S` following `π` if it ends in `e`, and `0` otherwise. The
termination probability is `P(G) = ∑ π, P(G, π)`; its values lie in `[0, 1]`, deferred
as `terminationProb_mem_Icc`. `G` is almost surely terminating if `P(G) = 1`.

## References

- Naoki Kobayashi, Ugo Dal Lago and Charles Grellois, *On the Termination Problem for
  Probabilistic Higher-Order Recursive Programs*, Logical Methods in Computer Science
  16(4), Article 2, 2020, https://doi.org/10.23638/LMCS-16(4:2)2020; Definitions 2.1
  and 2.2 in Section 2 of arXiv:1811.02133v5, https://arxiv.org/abs/1811.02133v5.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

namespace Cslib.ProbabilisticHORS

open Cslib.Languages.LambdaCalculus.Stlc
open scoped CslibStlc

/-- **Ground base type.** The single base type `o` of probabilistic higher-order recursion
schemes; their kinds are the simple types `Ty PHORSBase`. -/
inductive PHORSBase where
  | o : PHORSBase
  deriving DecidableEq, Repr

/-- **Ground kind.** The kind `o`, as a simple type over `PHORSBase`. -/
abbrev ground : Ty PHORSBase := .base .o

/-- **Order of a kind.** `order o = 0` and
`order (κ₁ → κ₂) = max (order κ₁ + 1) (order κ₂)`. -/
def kindOrder : Ty PHORSBase → ℕ
  | .base _ => 0
  | .arr a b => max (kindOrder a + 1) (kindOrder b)

/-- **Argument context of a kind.** The list of argument kinds of `κ₁ → ⋯ → κₖ → o`,
outermost binder first: `[κ₁, …, κₖ]`. De Bruijn index `0` is `x₁`, the outermost binder
(first argument); substitution supplies the actual arguments in this order. -/
def argCtx : Ty PHORSBase → List (Ty PHORSBase)
  | .base _ => []
  | .arr a b => a :: argCtx b

/-- **Result kind of a kind.** Drops leading arrows:
`resultKind (κ₁ → ⋯ → κₖ → κ) = κ`. -/
def resultKind : Ty PHORSBase → Ty PHORSBase
  | .base b => .base b
  | .arr _ b => resultKind b

/-- **Applicative terms.** `e` (termination) and `Ω` (divergence) at kind `o`, de Bruijn
variables, non-terminals at their assigned kinds, and application; no abstraction. -/
inductive ATm (NT : Type) (sig : NT → Ty PHORSBase) :
    List (Ty PHORSBase) → Ty PHORSBase → Type where
  | e {Γ : List (Ty PHORSBase)} : ATm NT sig Γ ground
  | omega {Γ : List (Ty PHORSBase)} : ATm NT sig Γ ground
  | var {A : Ty PHORSBase} {Γ : List (Ty PHORSBase)} :
      Var Γ A → ATm NT sig Γ A
  | nt {Γ : List (Ty PHORSBase)} (F : NT) : ATm NT sig Γ (sig F)
  | app {A B : Ty PHORSBase} {Γ : List (Ty PHORSBase)} :
      ATm NT sig Γ (A ⇒ B) → ATm NT sig Γ A → ATm NT sig Γ B

/-- **Substitution environments for applicative terms.** For contexts `Γ` and `Δ`, an
environment from `Γ` to `Δ` assigns to every kind `A` and every variable of kind `A` in
`Γ` an applicative term of kind `A` in context `Δ`. -/
abbrev Env (NT : Type) (sig : NT → Ty PHORSBase)
    (Γ Δ : List (Ty PHORSBase)) : Type :=
  ∀ {A}, Var Γ A → ATm NT sig Δ A

namespace ATm

/-- **Renaming an applicative term.** For a renaming `ρ` from `Γ` to `Δ`, the renaming of a
term along `ρ` renames its free variables, leaving `e`, `Ω` and non-terminals fixed. -/
def rename {NT : Type} {sig : NT → Ty PHORSBase} {Γ Δ : List (Ty PHORSBase)}
    (ρ : Ren Γ Δ) {A : Ty PHORSBase} : ATm NT sig Γ A → ATm NT sig Δ A
  | .e => .e
  | .omega => .omega
  | .var x => .var (ρ x)
  | .nt F => .nt F
  | .app f a => .app (rename ρ f) (rename ρ a)

/-- **Substituting in an applicative term.** For an environment `σ` from `Γ` to `Δ`, the
substitution instance of a term replaces each free variable `x` by `σ x`, leaving `e`, `Ω`
and non-terminals fixed. -/
def subst {NT : Type} {sig : NT → Ty PHORSBase} {Γ Δ : List (Ty PHORSBase)}
    (σ : Env NT sig Γ Δ) {A : Ty PHORSBase} : ATm NT sig Γ A → ATm NT sig Δ A
  | .e => .e
  | .omega => .omega
  | .var x => σ x
  | .nt F => .nt F
  | .app f a => .app (subst σ f) (subst σ a)

end ATm

/-- **Weakening a closed term.** View a closed applicative term in any context. -/
def weakenClosed {NT : Type} {sig : NT → Ty PHORSBase}
    {A : Ty PHORSBase} {Γ : List (Ty PHORSBase)} (a : ATm NT sig [] A) :
    ATm NT sig Γ A :=
  ATm.rename (Γ := []) (fun y => nomatch y) a

/-- **Substituting the first argument.** Substitute the closed term `a` for de Bruijn index
`0` (the outermost binder `x₁`) and shift every other variable down by one. -/
def substFirst {NT : Type} {sig : NT → Ty PHORSBase}
    {A B : Ty PHORSBase} {Γ : List (Ty PHORSBase)}
    (a : ATm NT sig [] A) : ATm NT sig (A :: Γ) B → ATm NT sig Γ B :=
  ATm.subst (fun {C} (x : Var (A :: Γ) C) => match x with
    | .zero => weakenClosed a
    | .succ y => .var y)

/-- **Applicative spines.** A spine from `κ` to `C` is the closed argument terms witnessing
the application of a head of kind `κ` to kind `C`: no arguments when `κ = C`, and
otherwise a first argument of kind `A` followed by a spine from `B` to `C` when
`κ = A ⇒ B`. -/
inductive Spine (NT : Type) (sig : NT → Ty PHORSBase) :
    Ty PHORSBase → Ty PHORSBase → Type where
  | nil {κ : Ty PHORSBase} : Spine NT sig κ κ
  | cons {A B C : Ty PHORSBase} :
      ATm NT sig [] A → Spine NT sig B C → Spine NT sig (A ⇒ B) C

/-- **Extending a spine.** Append one more argument to a spine ending in an arrow kind:
given a spine from `κ` to `D` with `D = A ⇒ B` and an argument of kind `A`, produce a
spine from `κ` to `B`. -/
def Spine.append {NT : Type} {sig : NT → Ty PHORSBase} :
    {κ D A B : Ty PHORSBase} → Spine NT sig κ D → D = (A ⇒ B) →
      ATm NT sig [] A → Spine NT sig κ B
  | _, _, _, _, .nil, rfl, a => .cons a .nil
  | _, _, _, _, .cons a' sp', rfl, a => .cons a' (append sp' rfl a)

/-- **Heads of applicative terms.** Peeling all applications off a closed term leaves `e`,
`Ω` or a non-terminal at its assigned kind. -/
inductive Head (NT : Type) (sig : NT → Ty PHORSBase) : Ty PHORSBase → Type where
  | e : Head NT sig ground
  | omega : Head NT sig ground
  | nt (F : NT) : Head NT sig (sig F)

/-- **Head-spine decomposition.** Peel all applications off a closed applicative term,
returning its head and the spine of closed arguments applied to it. -/
def peel {NT : Type} {sig : NT → Ty PHORSBase} {C : Ty PHORSBase} :
    ATm NT sig [] C → Σ κ, Head NT sig κ × Spine NT sig κ C
  | .e => ⟨ground, .e, .nil⟩
  | .omega => ⟨ground, .omega, .nil⟩
  | .var x => nomatch x
  | .nt F => ⟨sig F, .nt F, .nil⟩
  | .app f a =>
      let ⟨κ, h, sp⟩ := peel f
      ⟨κ, h, sp.append rfl a⟩

/-- **Substituting a spine.** Substitute the closed arguments carried by a spine from `κ`
to `o` for the variables of a rule body over `argCtx κ`, in order: the first argument for
de Bruijn index `0` (`x₁`). -/
def spineSubst {NT : Type} {sig : NT → Ty PHORSBase} :
    {κ : Ty PHORSBase} → Spine NT sig κ ground → ATm NT sig (argCtx κ) ground →
      ATm NT sig [] ground
  | _, .nil, body => body
  | _, .cons a sp', body => spineSubst sp' (substFirst a body)

/-- **Probabilistic higher-order recursion scheme.** A triple `G = (N, R, S)`: a kind
assignment `N` on a finite set of non-terminals, one probabilistic rewrite rule per
non-terminal, and a start symbol of ground kind (Kobayashi, Dal Lago and Grellois,
Definition 2.1). -/
structure PHORS where
  /-- The finite set of non-terminals. -/
  NT : Type
  /-- Finiteness of the non-terminal set. -/
  ntFintype : Fintype NT
  /-- The kind assignment `N`. -/
  sig : NT → Ty PHORSBase
  /-- Every non-terminal kind ends in `o`: `N(F) = κ₁ → ⋯ → κₖ → o`. -/
  resultGround : ∀ F, resultKind (sig F) = ground
  /-- The choice probability `p` of the left-hand side, per non-terminal. -/
  prob : NT → ℚ
  /-- The choice probability is nonnegative. -/
  probNonneg : ∀ F, 0 ≤ prob F
  /-- The choice probability is at most `1`. -/
  probLeOne : ∀ F, prob F ≤ 1
  /-- Left-hand sides: applicative terms of kind `o` under `N` and the arguments. -/
  ruleL : ∀ F, ATm NT sig (argCtx (sig F)) ground
  /-- Right-hand sides: applicative terms of kind `o` under `N` and the arguments. -/
  ruleR : ∀ F, ATm NT sig (argCtx (sig F)) ground
  /-- The start symbol. -/
  start : NT
  /-- The start symbol has ground kind: `N(S) = o`. -/
  startGround : sig start = ground

/-- **Order of a scheme.** The largest order of the kinds of its non-terminals. -/
def schemeOrder (G : PHORS) : ℕ :=
  letI := G.ntFintype
  Finset.univ.sup (fun F => kindOrder (G.sig F))

/-- **Start term.** The start symbol `S` as a closed term of ground kind. -/
def startTerm (G : PHORS) : ATm G.NT G.sig [] ground :=
  cast (congrArg (ATm G.NT G.sig []) G.startGround) (ATm.nt G.start)

/-- **One-step probabilistic head reduction.** If the closed ground term `t` has head
`F t₁ ⋯ tₖ`, rewrite it to the substitution instance of `tL` (for `true`, the `L` choice)
with weight `p` or of `tR` (for `false`, the `R` choice) with weight `1 - p`. Terms headed
by `e` or `Ω` do not reduce. -/
def headStepW (G : PHORS) (t : ATm G.NT G.sig [] ground) (b : Bool) :
    Option (ATm G.NT G.sig [] ground × ℝ) :=
  match peel t with
  | ⟨_, .e, _⟩ => none
  | ⟨_, .omega, _⟩ => none
  | ⟨_, .nt F, sp⟩ =>
      let body := if b then G.ruleL F else G.ruleR F
      let w := if b then (G.prob F : ℝ) else 1 - (G.prob F : ℝ)
      some (spineSubst sp body, w)

/-- **Runs.** Rewrite from `t` along the word `π` of probabilistic choices (`true` for `L`,
`false` for `R`), returning the final term and the product of the step weights, or `none`
if the run gets stuck before the word is consumed. -/
def runW (G : PHORS) (t : ATm G.NT G.sig [] ground) :
    List Bool → Option (ATm G.NT G.sig [] ground × ℝ)
  | [] => some (t, 1)
  | b :: π =>
      match headStepW G t b with
      | none => none
      | some (t', w) =>
          match runW G t' π with
          | none => none
          | some (t'', w') => some (t'', w * w')

/-- **Path value.** `P(G, π)` is the product of the probabilities along the rewriting
sequence from the start symbol following `π` (`true` for `L`, `false` for `R`) if that
sequence ends in `e`, and `0` otherwise. -/
def pathProb (G : PHORS) (π : List Bool) : ℝ :=
  match runW G (startTerm G) π with
  | some (.e, w) => w
  | _ => 0

/-- **Termination probability.** The probability `P(G) = ∑ π, P(G, π)` that rewriting from
the start symbol reaches the terminating constant `e`, where `π` ranges over words in
`{L, R}⋆` of probabilistic choices and `P(G, π)` (`pathProb`) is the product of the
probabilities along the rewriting sequence from `S` following `π` if it ends in `e`, and
`0` otherwise. The value lies in `[0, 1]` (`terminationProb_mem_Icc`) (Kobayashi, Dal Lago
and Grellois, Definition 2.2). `G` is almost surely terminating if `P(G) = 1`
(`IsAlmostSurelyTerminating`). -/
noncomputable def terminationProb (G : PHORS) : ℝ :=
  ∑' π : List Bool, pathProb G π

/-- **Termination probability bounds.** The termination probability `P(G)` lies in `[0, 1]`
(Kobayashi, Dal Lago and Grellois, Definition 2.2, where the range is stated as part of
the definition of `P(G)`). -/
theorem_wanted terminationProb_mem_Icc (G : PHORS) :
  0 ≤ terminationProb G ∧ terminationProb G ≤ 1

/-- **Almost-sure termination.** `G` is almost surely terminating if its termination
probability equals `1` (Kobayashi, Dal Lago and Grellois, Definition 2.2). -/
def IsAlmostSurelyTerminating (G : PHORS) : Prop :=
  terminationProb G = 1

end Cslib.ProbabilisticHORS

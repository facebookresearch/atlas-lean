/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Data.Set.Basic

@[expose] public section

/-!
# Quantified modal logic over expanding domains

The language has countably many predicate letters of each arity. Individual terms are variables;
there are no individual constants, function symbols, or equality. `Formula n` is the type of
formulas whose free variables are among `Fin n`, with the newest bound variable at zero. Falsity
is a Boolean connective, not an individual constant.

A predicate Kripke frame assigns each world a nonempty subset of a common carrier. Domains may
expand along accessibility edges. The box transports the existing assignment along an edge;
a universal quantifier ranges only over the current world's domain. Constant domains mean
constancy along edges, not across unrelated worlds.

`Derivable L` is classical predicate logic plus the embedded theorems of the propositional
modal logic `L`, closed under predicate substitution, modus ponens, generalization, and
necessitation. The classical axioms are presented as all classically valid box-free formulas.
No completeness or undecidability result is asserted here.

## Reference

* M. Rybakov and D. Shkatov, *Undecidability of first-order modal and intuitionistic logics with
  two variables and one monadic predicate letter*, Studia Logica 107 (2019), 695–717,
  [arXiv:1706.05060v5](https://arxiv.org/abs/1706.05060v5), §2.1.
-/

namespace Cslib.Modal.Quantified

universe u v

/-- A first-order modal formula in a context of `n` individual variables. -/
inductive Formula : ℕ → Type
  | atom {n arity : ℕ} (letter : ℕ) (args : Fin arity → Fin n) : Formula n
  | bot {n : ℕ} : Formula n
  | conj {n : ℕ} : Formula n → Formula n → Formula n
  | neg {n : ℕ} : Formula n → Formula n
  | box {n : ℕ} : Formula n → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n

namespace Formula

variable {n m : ℕ}

/-- Implication in the Boolean language. -/
def imp (p q : Formula n) : Formula n := .neg (.conj p (.neg q))

/-- Disjunction in the Boolean language. -/
def disj (p q : Formula n) : Formula n := .neg (.conj (.neg p) (.neg q))

/-- Existential quantification is the dual of universal quantification. -/
def ex (φ : Formula (n + 1)) : Formula n := .neg (.all (.neg φ))

/-- Possibility is the dual of necessity. -/
def dia (φ : Formula n) : Formula n := .neg (.box (.neg φ))

/-- Rename free variables, leaving the variable bound by each quantifier in its new zero slot. -/
def rename : {n m : ℕ} → (Fin n → Fin m) → Formula n → Formula m
  | _, _, ρ, .atom p args => .atom p (ρ ∘ args)
  | _, _, _, .bot => .bot
  | _, _, ρ, .conj p q => .conj (rename ρ p) (rename ρ q)
  | _, _, ρ, .neg p => .neg (rename ρ p)
  | _, _, ρ, .box p => .box (rename ρ p)
  | _, _, ρ, .all p => .all (rename (Fin.cases 0 (Fin.succ ∘ ρ)) p)

/-- A replacement for an `arity`-ary predicate has `arity` argument slots, followed by `m`
ambient parameter slots. The replacements are chosen simultaneously for all predicates. -/
abbrev PredicateSubstitution (m : ℕ) := (arity : ℕ) → ℕ → Formula (arity + m)

/-- Uniformly replace predicates, interpreting their ambient parameters by `ρ`.
Under a binder the ambient slots shift, so newly bound variables cannot capture them. -/
def substPred (σ : PredicateSubstitution m) :
    {n : ℕ} → (Fin m → Fin n) → Formula n → Formula n
  | _, ρ, .atom p args => (σ _ p).rename (Fin.addCases args ρ)
  | _, _, .bot => .bot
  | _, ρ, .conj p q => .conj (substPred σ ρ p) (substPred σ ρ q)
  | _, ρ, .neg p => .neg (substPred σ ρ p)
  | _, ρ, .box p => .box (substPred σ ρ p)
  | _, ρ, .all p => .all (substPred σ (Fin.succ ∘ ρ) p)

/-- An ordinary modal proposition letter embeds as a nullary predicate. -/
def ofModal : Cslib.Modal.Formula ℕ → Formula n
  | .atom p => .atom p Fin.elim0
  | .bot => .bot
  | .imp p q => (ofModal p).imp (ofModal q)
  | .box p => .box (ofModal p)

/-- The fragment of classical predicate logic contains no boxes. -/
def BoxFree : {n : ℕ} → Formula n → Prop
  | _, .atom _ _ | _, .bot => True
  | _, .conj p q => p.BoxFree ∧ q.BoxFree
  | _, .neg p | _, .all p => p.BoxFree
  | _, .box _ => False

end Formula

/-- A predicate frame over a common carrier of individuals, with expanding nonempty domains. -/
structure PredicateFrame (World : Type u) (Individual : Type v) where
  /-- There is at least one world. -/
  nonempty_world : Nonempty World
  /-- The accessibility relation. -/
  rel : World → World → Prop
  /-- The individuals available at each world. -/
  domain : World → Set Individual
  /-- Each world has at least one individual. -/
  nonempty_domain : ∀ w, (domain w).Nonempty
  /-- All individuals available at a world remain available at every successor. -/
  expanding : ∀ ⦃w z⦄, rel w z → domain w ⊆ domain z

namespace PredicateFrame

variable {World : Type u} {Individual : Type v}

/-- The type of individuals available at `w`. -/
abbrev At (F : PredicateFrame World Individual) (w : World) := {x // x ∈ F.domain w}

/-- An interpretation assigns an `arity`-ary predicate on the local domain to each letter. -/
abbrev Interpretation (F : PredicateFrame World Individual) :=
  (w : World) → (arity : ℕ) → ℕ → (Fin arity → F.At w) → Prop

/-- A frame has constant domains if they agree at the two ends of every accessibility edge. -/
def ConstantDomains (F : PredicateFrame World Individual) : Prop :=
  ∀ ⦃w z⦄, F.rel w z → F.domain w = F.domain z

/-- Transport an individual along an accessibility edge, keeping its underlying value. -/
def transport (F : PredicateFrame World Individual) {w z : World} (h : F.rel w z) :
    F.At w → F.At z := fun x => ⟨x.val, F.expanding h x.property⟩

end PredicateFrame

/-- A predicate Kripke model consists of a frame and an interpretation on that frame. -/
structure PredicateModel (World : Type u) (Individual : Type v) where
  /-- The underlying frame with its domains. -/
  frame : PredicateFrame World Individual
  /-- Interpretation of predicate letters, indexed by world and arity. -/
  interp : frame.Interpretation

namespace PredicateModel

variable {World : Type u} {Individual : Type v}

/-- Satisfaction at a world under a locally admissible assignment. The box retains the same
individuals at successor worlds; the universal quantifier varies only the newest variable. -/
def Satisfies (M : PredicateModel World Individual) :
    (w : World) → {n : ℕ} → Formula n → (Fin n → M.frame.At w) → Prop
  | w, _, .atom p args, g => M.interp w _ p (g ∘ args)
  | _, _, .bot, _ => False
  | w, _, .conj p q, g => Satisfies M w p g ∧ Satisfies M w q g
  | w, _, .neg p, g => ¬ Satisfies M w p g
  | w, _, .box p, g => ∀ z (h : M.frame.rel w z), Satisfies M z p (M.frame.transport h ∘ g)
  | w, _, .all p, g => ∀ x : M.frame.At w, Satisfies M w p (Fin.cases x g)

/-- A formula is valid in a model when it holds at every world under every local assignment. -/
def Valid (M : PredicateModel World Individual) {n : ℕ} (p : Formula n) : Prop :=
  ∀ w g, M.Satisfies w p g

/-- The ordinary Kripke model obtained by reading only nullary predicate letters. -/
def propositional (M : PredicateModel World Individual) : Cslib.Modal.KripkeModel World ℕ where
  nonempty_world := M.frame.nonempty_world
  rel := M.frame.rel
  valuation w p := M.interp w 0 p Fin.elim0

/-- The embedding of ordinary modal syntax has the same truth value in every local assignment. -/
theorem satisfies_ofModal (M : PredicateModel World Individual) {n : ℕ}
    (p : Cslib.Modal.Formula ℕ) (w : World) (g : Fin n → M.frame.At w) :
    M.Satisfies w (Formula.ofModal p) g ↔ M.propositional.Satisfies w p := by
  classical
  induction p generalizing w with
  | atom a =>
    have h : g ∘ (Fin.elim0 : Fin 0 → Fin n) = Fin.elim0 :=
      funext fun i => Fin.elim0 i
    simp [Formula.ofModal, Satisfies, propositional, Cslib.Modal.KripkeModel.Satisfies, h]
  | bot => rfl
  | imp p q ihp ihq =>
    simp only [Formula.ofModal, Formula.imp, Satisfies, Cslib.Modal.KripkeModel.Satisfies,
      ihp, ihq]
    constructor
    · intro h hp
      exact Classical.byContradiction fun hq => h ⟨hp, hq⟩
    · intro h hpq
      exact hpq.2 (h hpq.1)
  | box p ih =>
    simp only [Formula.ofModal, Satisfies, Cslib.Modal.KripkeModel.Satisfies, propositional, ih]

/-- An ordinary predicate interpretation, without worlds. -/
abbrev ClassicalValuation (Individual : Type v) :=
  (arity : ℕ) → ℕ → (Fin arity → Individual) → Prop

/-- View a classical predicate interpretation as a single reflexive world with the full domain. -/
def ofClassical [Nonempty Individual] (V : ClassicalValuation Individual) :
    PredicateModel Unit Individual where
  frame :=
    { nonempty_world := ⟨()⟩
      rel := fun _ _ => True
      domain := fun _ => Set.univ
      nonempty_domain := by
        intro _
        obtain ⟨x⟩ := (inferInstance : Nonempty Individual)
        exact ⟨x, Set.mem_univ x⟩
      expanding := by
        intro _ _ _ _ hx
        exact hx }
  interp _ k p g := V k p (fun i => (g i).val)

end PredicateModel

/-- A formula holds on a predicate frame if all interpretations on that frame validate it. -/
def PredicateFrame.Valid {World : Type u} {Individual : Type v}
    (F : PredicateFrame World Individual) {n : ℕ} (p : Formula n) : Prop :=
  ∀ V : F.Interpretation, (PredicateModel.mk F V).Valid p

/-- Classical predicate logic in this language: all classically valid box-free formulas.
The universe of individuals considered in the classical interpretations is `v`. -/
def QCl {n : ℕ} (p : Formula n) : Prop :=
  p.BoxFree ∧ ∀ (Individual : Type v) [Nonempty Individual]
    (V : PredicateModel.ClassicalValuation Individual), (PredicateModel.ofClassical V).Valid p

/-- The quantified counterpart of `L`: the least family containing the classical predicate axioms
and the embedded propositional modal logic, closed under the four rules of §2.1. -/
inductive Derivable (L : Set (Cslib.Modal.Formula ℕ)) : {n : ℕ} → Formula n → Prop
  | classicalAxiom {n : ℕ} {p : Formula n} : QCl.{v} p → Derivable L p
  | modalAxiom {n : ℕ} {p : Cslib.Modal.Formula ℕ} :
      p ∈ L → Derivable L (Formula.ofModal (n := n) p)
  | subst {n : ℕ} {p : Formula n} (σ : Formula.PredicateSubstitution n) :
      Derivable L p → Derivable L (p.substPred σ id)
  | mp {n : ℕ} {p q : Formula n} : Derivable L (p.imp q) → Derivable L p → Derivable L q
  | gen {n : ℕ} {p : Formula (n + 1)} : Derivable L p → Derivable L (.all p)
  | nec {n : ℕ} {p : Formula n} : Derivable L p → Derivable L (.box p)

/-- Any family containing the axioms and closed under the rules contains every theorem of `QL`. -/
theorem Derivable.least {L : Set (Cslib.Modal.Formula ℕ)} (T : (n : ℕ) → Formula n → Prop)
    (hcl : ∀ {n} {p : Formula n}, QCl.{v} p → T n p)
    (hmodal : ∀ {n} {p}, p ∈ L → T n (Formula.ofModal p))
    (hsubst : ∀ {n} {p : Formula n} (σ : Formula.PredicateSubstitution n),
      T n p → T n (p.substPred σ id))
    (hmp : ∀ {n} {p q : Formula n}, T n (p.imp q) → T n p → T n q)
    (hgen : ∀ {n} {p : Formula (n + 1)}, T (n + 1) p → T n (.all p))
    (hnec : ∀ {n} {p : Formula n}, T n p → T n (.box p))
    {n : ℕ} {p : Formula n} (h : Derivable.{v} L p) : T n p := by
  induction h with
  | classicalAxiom hp => exact hcl hp
  | modalAxiom hp => exact hmodal hp
  | subst σ _ ih => exact hsubst σ ih
  | mp _ _ ihp ihq => exact hmp ihp ihq
  | gen _ ih => exact hgen ih
  | nec _ ih => exact hnec ih

/-- A closed formula is syntactically satisfiable in the quantified counterpart of `L` when
its negation is not a theorem. This makes no Kripke completeness assumption. -/
def IsSatisfiable (L : Set (Cslib.Modal.Formula ℕ)) (p : Formula 0) : Prop :=
  ¬ Derivable.{v} L p.neg

end Cslib.Modal.Quantified

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Grzegorczyk
public import CSLibExt.Logics.Modal.ProvabilityLogic.Basic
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

`Derivable Λ` contains classical predicate logic and the embedded theorems of `K ⊕ Λ`, where
`Λ` supplies extra propositional axioms. The rules are predicate substitution, modus ponens,
generalization and necessitation. The semantic logics quantify over classes of underlying
Kripke frames, not just over interpretations on one choice of domains. No completeness,
incompleteness or undecidability result is asserted here.

## Reference

* M. Rybakov and D. Shkatov, *Undecidability of first-order modal and intuitionistic logics with
  two variables and one monadic predicate letter*, Studia Logica 107 (2019), 695–717,
  [arXiv:1706.05060v5](https://arxiv.org/abs/1706.05060v5), §2.1.
-/

namespace Cslib.Modal.Quantified

universe u v

/-- Formulas over `Fin n` have predicate applications, primitive falsity, conjunction, negation,
a modal box, and a universal binder whose body uses slot `0` for the newest variable. -/
inductive Formula : ℕ → Type
  | atom {n arity : ℕ} (letter : ℕ) (args : Fin arity → Fin n) : Formula n
  | bot {n : ℕ} : Formula n
  | conj {n : ℕ} : Formula n → Formula n → Formula n
  | neg {n : ℕ} : Formula n → Formula n
  | box {n : ℕ} : Formula n → Formula n
  | all {n : ℕ} : Formula (n + 1) → Formula n

namespace Formula

variable {n m : ℕ}

/-- Define implication `p → q` as `¬(p ∧ ¬q)`. -/
def imp (p q : Formula n) : Formula n := .neg (.conj p (.neg q))

/-- Define disjunction `p ∨ q` as `¬(¬p ∧ ¬q)`. -/
def disj (p q : Formula n) : Formula n := .neg (.conj (.neg p) (.neg q))

/-- Define `∃x, φ` as `¬∀x, ¬φ`. -/
def ex (φ : Formula (n + 1)) : Formula n := .neg (.all (.neg φ))

/-- Define `◇φ` as `¬□¬φ`. -/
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

/-- Embed ordinary modal formulas by turning proposition letters into zero-argument predicate
applications, preserving falsity and boxes, and translating implication to `¬(p ∧ ¬q)`. -/
def ofModal : Cslib.Modal.Formula ℕ → Formula n
  | .atom p => .atom p Fin.elim0
  | .bot => .bot
  | .imp p q => (ofModal p).imp (ofModal q)
  | .box p => .box (ofModal p)

/-- A formula is box-free if it contains no occurrence of `□`, including under binders. -/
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

/-- Satisfaction at `w` under a local assignment. A predicate application is true when its
assigned tuple belongs to the letter's interpretation at `w`; falsity, conjunction and negation
have their Boolean truth conditions. The box tests every successor with the same individuals.
Universal quantification tests every value in `D(w)` for the new zero slot. -/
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

/-- A formula is true on `(World, R)` if every expanding-domain predicate frame over `R`,
on every individual carrier in `Type (max u v)`, validates it. The carrier universe is at least
that of `World`, so it can accommodate an individual for each world when needed. -/
def FrameValid {World : Type u} (R : World → World → Prop) {n : ℕ} (p : Formula n) : Prop :=
  ∀ (Individual : Type (max u v)) (F : PredicateFrame World Individual), F.rel = R → F.Valid p

/-- A class of Kripke frames, specified by a property of the accessibility relation. -/
abbrev FrameClass := (World : Type u) → (World → World → Prop) → Prop

/-- A formula is valid in a frame class when it is true on every nonempty frame in it.
The worlds have type in universe `u`; each individual's carrier is tested at universe `max u v`,
as in `FrameValid`. -/
def ClassValid (C : FrameClass.{u}) {n : ℕ} (p : Formula n) : Prop :=
  ∀ (World : Type u) [Nonempty World] (R : World → World → Prop),
    C World R → FrameValid.{u, v} R p

/-- GL frames are irreflexive, transitive and conversely well-founded: there is no infinite
ascending accessibility chain. -/
def IsGLFrame (World : Type u) (R : World → World → Prop) : Prop :=
  (∀ x, ¬ R x x) ∧ (∀ ⦃x y z⦄, R x y → R y z → R x z) ∧ WellFounded (flip R)

/-- Grz frames are exactly reflexive closures of GL frames on the same worlds. -/
def IsGrzFrame (World : Type u) (R : World → World → Prop) : Prop :=
  ∃ S : World → World → Prop, IsGLFrame World S ∧ ∀ x y, R x y ↔ x = y ∨ S x y

/-- Quantified GL validity on the GL frames and individual carriers at the universes of
`ClassValid`. -/
def QGLSem {n : ℕ} (p : Formula n) : Prop := ClassValid.{u, v} IsGLFrame p

/-- Quantified Grz validity on the Grz frames and individual carriers at the universes of
`ClassValid`. -/
def QGrzSem {n : ℕ} (p : Formula n) : Prop := ClassValid.{u, v} IsGrzFrame p

/-- Classical predicate logic consists of box-free formulas valid in every nonempty classical
model at the chosen individual universe `v`. This universe is independent of the world and
individual universes used by `FrameValid`; no soundness bridge between them is asserted. -/
def QCl {n : ℕ} (p : Formula n) : Prop :=
  p.BoxFree ∧ ∀ (Individual : Type v) [Nonempty Individual]
    (V : PredicateModel.ClassicalValuation Individual), (PredicateModel.ofClassical V).Valid p

/-- The quantified logic generated by propositional extra axioms `Λ` is the least family that
contains all classically valid box-free formulas and all theorems of `K ⊕ Λ` embedded using
nullary predicates, and is closed under predicate substitution, modus ponens, generalization,
and necessitation. In particular, the empty extra axiom set already contributes K. -/
inductive Derivable (Λ : Set (Cslib.Modal.Formula ℕ)) : {n : ℕ} → Formula n → Prop
  | classicalAxiom {n : ℕ} {p : Formula n} : QCl.{v} p → Derivable Λ p
  | modalAxiom {n : ℕ} {p : Cslib.Modal.Formula ℕ} :
      Cslib.Modal.Derivable Λ p → Derivable Λ (Formula.ofModal (n := n) p)
  | subst {n : ℕ} {p : Formula n} (σ : Formula.PredicateSubstitution n) :
      Derivable Λ p → Derivable Λ (p.substPred σ id)
  | mp {n : ℕ} {p q : Formula n} : Derivable Λ (p.imp q) → Derivable Λ p → Derivable Λ q
  | gen {n : ℕ} {p : Formula (n + 1)} : Derivable Λ p → Derivable Λ (.all p)
  | nec {n : ℕ} {p : Formula n} : Derivable Λ p → Derivable Λ (.box p)

/-- Any family with the same axioms and closure properties contains every theorem of `QL`. -/
theorem Derivable.least {Λ : Set (Cslib.Modal.Formula ℕ)} (T : (n : ℕ) → Formula n → Prop)
    (hcl : ∀ {n} {p : Formula n}, QCl.{v} p → T n p)
    (hmodal : ∀ {n} {p}, Cslib.Modal.Derivable Λ p → T n (Formula.ofModal p))
    (hsubst : ∀ {n} {p : Formula n} (σ : Formula.PredicateSubstitution n),
      T n p → T n (p.substPred σ id))
    (hmp : ∀ {n} {p q : Formula n}, T n (p.imp q) → T n p → T n q)
    (hgen : ∀ {n} {p : Formula (n + 1)}, T (n + 1) p → T n (.all p))
    (hnec : ∀ {n} {p : Formula n}, T n p → T n (.box p))
    {n : ℕ} {p : Formula n} (h : Derivable.{v} Λ p) : T n p := by
  induction h with
  | classicalAxiom hp => exact hcl hp
  | modalAxiom hp => exact hmodal hp
  | subst σ _ ih => exact hsubst σ ih
  | mp _ _ ihp ihq => exact hmp ihp ihq
  | gen _ ih => exact hgen ih
  | nec _ ih => exact hnec ih

/-- Quantified K has no extra propositional axiom scheme. -/
abbrev QK {n : ℕ} : Formula n → Prop := Derivable.{v} Cslib.Modal.Axioms.K

/-- Quantified T adds `□p → p` to K. -/
abbrev QT {n : ℕ} : Formula n → Prop := Derivable.{v} Cslib.Modal.Axioms.T

/-- Quantified D adds `□p → ◇p` to K. -/
abbrev QD {n : ℕ} : Formula n → Prop := Derivable.{v} (Set.range Cslib.Modal.Formula.axiomD)

/-- Quantified K4 adds `□p → □□p` to K. -/
abbrev QK4 {n : ℕ} : Formula n → Prop := Derivable.{v} Cslib.Modal.Axioms.K4

/-- Quantified S4 adds T and 4 to K. -/
abbrev QS4 {n : ℕ} : Formula n → Prop := Derivable.{v} Cslib.Modal.Axioms.S4

/-- Quantified KB adds the symmetry axiom `p → □◇p` to K. -/
abbrev QKB {n : ℕ} : Formula n → Prop := Derivable.{v} (Set.range Cslib.Modal.Formula.axiomB)

/-- Quantified KTB adds both T and the symmetry axiom to K. -/
abbrev QKTB {n : ℕ} : Formula n → Prop :=
  Derivable.{v} (Cslib.Modal.Axioms.T ∪ Set.range Cslib.Modal.Formula.axiomB)

/-- Quantified GL adds Löb's axiom to K. -/
abbrev QGL {n : ℕ} : Formula n → Prop := Derivable.{v} Cslib.Modal.Axioms.GL

/-- Quantified Grz adds Grzegorczyk's axiom to S4. -/
abbrev QGrz {n : ℕ} : Formula n → Prop :=
  Derivable.{v} (Cslib.Modal.Axioms.S4 ∪ Cslib.Modal.Axioms.Grz)

/-- A closed formula is satisfiable relative to `L` when its negation does not belong to `L`.
The logic may be given syntactically or semantically; no completeness assumption is needed. -/
def IsSatisfiable (L : Formula 0 → Prop) (p : Formula 0) : Prop := ¬ L p.neg

end Cslib.Modal.Quantified

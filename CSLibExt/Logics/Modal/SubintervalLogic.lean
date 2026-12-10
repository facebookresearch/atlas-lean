/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Order.Cover
public import Mathlib.Order.Interval.Basic

@[expose] public section

/-!
# Logic of subintervals

The worlds are Mathlib's `NonemptyInterval`s: pairs of weakly ordered endpoints,
including singleton intervals. The only modality, `during`, looks for a proper
subinterval, which may share either endpoint with the current interval.
`SatisfiableIn` quantifies over the orders in a class and their interval labelings.
Decidability results are outside the scope of these definitions.

## References

* J. Marcinkowski and J. Michaliszyn, *The Ultimate Undecidability Result for the
  Halpern–Shoham Logic*, LICS 2011, pp. 377–386, <https://doi.org/10.1109/LICS.2011.21>.
  The definitions are from §2 of [arXiv:1010.4529v1, *The Last Paper on the Halpern–Shoham
  Interval Temporal Logic*](https://arxiv.org/abs/1010.4529v1).
* J. Y. Halpern and Y. Shoham, *A propositional modal logic of time intervals*,
  Journal of the ACM 38(4):935–962, 1991, <https://doi.org/10.1145/115234.115351>.
-/

namespace Cslib.Modal.SubintervalLogic

universe u v

/-- `inner` is a proper subinterval of `outer` when it is strictly below `outer` in the
containment order on nonempty intervals. -/
def IsProperSubinterval {D : Type u} [PartialOrder D] (inner outer : NonemptyInterval D) : Prop :=
  inner < outer

/-- Proper containment means that the inner interval's endpoints lie within the outer interval
and the intervals are distinct. Either endpoint inequality can be an equality, but not both. -/
theorem isProperSubinterval_iff {D : Type u} [PartialOrder D] {inner outer : NonemptyInterval D} :
    IsProperSubinterval inner outer ↔
      outer.fst ≤ inner.fst ∧ inner.snd ≤ outer.snd ∧ inner ≠ outer := by
  simp only [IsProperSubinterval, lt_iff_le_and_ne, NonemptyInterval.le_def, and_assoc]

/-- The syntax of the subinterval fragment: atoms, negation, conjunction, and `during`.
The atom type is arbitrary; choosing a finite type gives a finite vocabulary. -/
inductive Formula (Atom : Type v) : Type v where
  | atom : Atom → Formula Atom
  | neg : Formula Atom → Formula Atom
  | and : Formula Atom → Formula Atom → Formula Atom
  | during : Formula Atom → Formula Atom

/-- An interval model over `D` labels each interval with the set of atoms true there. -/
structure Model (D : Type u) [LinearOrder D] (Atom : Type v) where
  /-- `label world atom` means `atom` belongs to the label of `world`. -/
  label : NonemptyInterval D → Atom → Prop

namespace Model

variable {D : Type u} [LinearOrder D] {Atom : Type v}

/-- Satisfaction at an interval: atoms are read from the labeling, Boolean connectives have their
usual meanings, and `during` requires a witness satisfying its argument on a proper subinterval. -/
def Satisfies (model : Model D Atom) (world : NonemptyInterval D) : Formula Atom → Prop
  | .atom atom => model.label world atom
  | .neg phi => ¬model.Satisfies world phi
  | .and phi psi => model.Satisfies world phi ∧ model.Satisfies world psi
  | .during phi => ∃ inner, IsProperSubinterval inner world ∧ model.Satisfies inner phi

/-- An atom holds exactly at intervals whose label contains it. -/
@[simp] theorem satisfies_atom (model : Model D Atom) (world : NonemptyInterval D) (atom : Atom) :
    model.Satisfies world (.atom atom) ↔ model.label world atom := Iff.rfl

/-- Negation holds exactly when its argument does not hold. -/
@[simp] theorem satisfies_neg (model : Model D Atom) (world : NonemptyInterval D)
    (phi : Formula Atom) :
    model.Satisfies world (.neg phi) ↔ ¬model.Satisfies world phi := Iff.rfl

/-- A conjunction holds exactly when both conjuncts hold at the current interval. -/
@[simp] theorem satisfies_and (model : Model D Atom) (world : NonemptyInterval D)
    (phi psi : Formula Atom) :
    model.Satisfies world (.and phi psi) ↔ model.Satisfies world phi ∧ model.Satisfies world psi :=
  Iff.rfl

/-- `during` holds exactly when its argument holds on some proper subinterval. -/
@[simp] theorem satisfies_during (model : Model D Atom) (world : NonemptyInterval D)
    (phi : Formula Atom) :
    model.Satisfies world (.during phi) ↔
      ∃ inner, IsProperSubinterval inner world ∧ model.Satisfies inner phi := Iff.rfl

/-- The underlying Kripke model has an edge from each interval to each of its proper
subintervals. The nonemptiness witness is needed only by the Kripke model type. -/
def toKripke (model : Model D Atom) (nonempty : Nonempty (NonemptyInterval D)) :
    KripkeModel (NonemptyInterval D) Atom where
  nonempty_world := nonempty
  rel outer inner := IsProperSubinterval inner outer
  valuation := model.label

end Model

/-- Translate subinterval formulas to basic modal formulas, interpreting `during` as diamond. -/
def Formula.toModal {Atom : Type v} : Formula Atom → Cslib.Modal.Formula Atom
  | .atom a => .atom a
  | .neg phi => phi.toModal.neg
  | .and phi psi => phi.toModal.and psi.toModal
  | .during phi => phi.toModal.dia

/-- The modal translation agrees with interval satisfaction. This comparison uses the classical
semantics of Kripke conjunction and diamond; interval satisfaction itself uses direct conjunction
and existential quantification. -/
theorem Model.satisfies_iff_toKripke {D : Type u} [LinearOrder D] {Atom : Type v}
    (model : Model D Atom) (nonempty : Nonempty (NonemptyInterval D))
    (world : NonemptyInterval D) (phi : Formula Atom) :
    model.Satisfies world phi ↔ (model.toKripke nonempty).Satisfies world phi.toModal := by
  induction phi generalizing world with
  | atom atom => rfl
  | neg phi ih => simp only [Model.satisfies_neg, Formula.toModal, KripkeModel.satisfies_neg, ih]
  | and phi psi ihPhi ihPsi =>
    simp only [Model.satisfies_and, Formula.toModal, KripkeModel.satisfies_and, ihPhi, ihPsi]
  | during phi ih =>
    simp only [Model.satisfies_during, Formula.toModal, KripkeModel.satisfies_dia,
      Model.toKripke, ih]

/-- `phi` is satisfiable in a class of linear orders if some order in the class has a labeling
and an initial interval satisfying `phi`. The class can depend on both the carrier and its order. -/
def SatisfiableIn {Atom : Type v} (orders : (D : Type u) → LinearOrder D → Prop)
    (phi : Formula Atom) : Prop :=
  ∃ (D : Type u) (order : LinearOrder D),
    letI := order
    orders D order ∧
      ∃ (model : Model D Atom) (world : NonemptyInterval D), model.Satisfies world phi

/-- A linear order is discrete if for every `a < b`, `a` has an immediate successor and `b` has
an immediate predecessor. A cover `x ⋖ y` means `x < y` with no point strictly between them. -/
def IsDiscrete (D : Type u) [LinearOrder D] : Prop :=
  ∀ ⦃a b : D⦄, a < b → (∃ next, a ⋖ next) ∧ ∃ prev, prev ⋖ b

end Cslib.Modal.SubintervalLogic

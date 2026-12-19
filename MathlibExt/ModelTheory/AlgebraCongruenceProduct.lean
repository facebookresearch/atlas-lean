/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.AlgebraCongruence

/-!
# Congruences defined coordinatewise on products

An operation on a product acts in each coordinate. A relation requiring both coordinate
relations is a congruence exactly when both factors are congruences. To recover either factor
from the product, use a fixed element of the other nonempty carrier.
-/

@[expose] public section

namespace FirstOrder.Language

open Structure

variable {L : Language} {A B : Type*} [L.Structure A] [L.Structure B]

/-- The coordinatewise structure on a binary product. This is an explicit definition, not an
instance. For languages with relations, both coordinates must satisfy a relation symbol. -/
@[instance_reducible]
def Structure.componentwiseProduct (L : Language) (A B : Type*)
    [L.Structure A] [L.Structure B] : L.Structure (A × B) where
  funMap f x := (funMap f (Prod.fst ∘ x), funMap f (Prod.snd ∘ x))
  RelMap r x := RelMap r (Prod.fst ∘ x) ∧ RelMap r (Prod.snd ∘ x)

variable [hA : L.IsFiniteTypeAlgebra A] [hB : L.IsFiniteTypeAlgebra B]

/-- The product of two nonempty finite-type algebras over the same language is again an
algebra of that finite type. This does not require finite carriers. -/
theorem isFiniteTypeAlgebra_componentwiseProduct :
    @IsFiniteTypeAlgebra L (A × B) (Structure.componentwiseProduct L A B) := by
  let _ : L.Structure (A × B) := Structure.componentwiseProduct L A B
  refine ⟨hA.isAlgebraic, hA.finite_functions, ?_⟩
  obtain ⟨a⟩ := hA.nonempty
  obtain ⟨b⟩ := hB.nonempty
  exact ⟨(a, b)⟩

/-- A relation defined by two coordinate relations is a product congruence exactly when each
coordinate relation is a congruence. This does not classify arbitrary product congruences. -/
theorem isAlgebraCongruence_componentwiseProduct_iff (r : A → A → Prop) (s : B → B → Prop) :
    let _ : L.Structure (A × B) := Structure.componentwiseProduct L A B
    let _ : L.IsFiniteTypeAlgebra (A × B) := isFiniteTypeAlgebra_componentwiseProduct
    IsAlgebraCongruence L (A × B) (fun x y => r x.1 y.1 ∧ s x.2 y.2) ↔
      IsAlgebraCongruence L A r ∧ IsAlgebraCongruence L B s := by
  let _ : L.Structure (A × B) := Structure.componentwiseProduct L A B
  let _ : L.IsFiniteTypeAlgebra (A × B) := isFiniteTypeAlgebra_componentwiseProduct
  constructor
  · intro h
    have hp := @Equivalence.of_isEquiv (A × B) (fun x y => r x.1 y.1 ∧ s x.2 y.2) h.isEquiv
    obtain ⟨a⟩ := hA.nonempty
    obtain ⟨b⟩ := hB.nonempty
    have ha : r a a := (hp.refl (a, b)).1
    have hb : s b b := (hp.refl (a, b)).2
    constructor
    · refine ⟨IsEquiv.of_equivalence ⟨fun x => (hp.refl (x, b)).1, ?_, ?_⟩, ?_⟩
      · intro x y hxy
        exact (hp.symm (x := (x, b)) (y := (y, b)) ⟨hxy, hb⟩).1
      · intro x y z hxy hyz
        exact (hp.trans (x := (x, b)) (y := (y, b)) (z := (z, b)) ⟨hxy, hb⟩ ⟨hyz, hb⟩).1
      · intro n f x y hxy
        exact (h.compatible f (fun i => (x i, b)) (fun i => (y i, b))
          (fun i => ⟨hxy i, hb⟩)).1
    · refine ⟨IsEquiv.of_equivalence ⟨fun x => (hp.refl (a, x)).2, ?_, ?_⟩, ?_⟩
      · intro x y hxy
        exact (hp.symm (x := (a, x)) (y := (a, y)) ⟨ha, hxy⟩).2
      · intro x y z hxy hyz
        exact (hp.trans (x := (a, x)) (y := (a, y)) (z := (a, z)) ⟨ha, hxy⟩ ⟨ha, hyz⟩).2
      · intro n f x y hxy
        exact (h.compatible f (fun i => (a, x i)) (fun i => (a, y i))
          (fun i => ⟨ha, hxy i⟩)).2
  · rintro ⟨hr, hs⟩
    have er := @Equivalence.of_isEquiv A r hr.isEquiv
    have es := @Equivalence.of_isEquiv B s hs.isEquiv
    refine ⟨IsEquiv.of_equivalence ⟨fun x => ⟨er.refl x.1, es.refl x.2⟩,
      fun h => ⟨er.symm h.1, es.symm h.2⟩,
      fun h h' => ⟨er.trans h.1 h'.1, es.trans h.2 h'.2⟩⟩, ?_⟩
    intro n f x y hxy
    exact ⟨hr.compatible f _ _ (fun i => (hxy i).1), hs.compatible f _ _ (fun i => (hxy i).2)⟩

end FirstOrder.Language

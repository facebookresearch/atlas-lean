/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import MathlibExt.RingTheory.DifferentialGraded.AugIdealAdicComparison

/-!
# Nilpotent augmentation ideals and the original adic comparison

Nilpotence means that an original lifted finite power map is zero.
The adjacent factor triangle propagates this vanishing to all later powers.
Their quotient projections and transitions are then isomorphisms, so the
original inverse tower is eventually constant at the nilpotence bound.

The native eventually constant limit criterion makes the cone of the
augmentation ideal a limit cone. Limit uniqueness therefore makes its
canonical adic comparison invertible. The theorem keeps the stated existence
of the limit of this tower and the actual zero-power witness; no additional
associativity of an arbitrary reduced multiplication candidate is used.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CochainComplex

variable {R : Type*} [CommRing R]
variable {A : CochainComplex (ModuleCat R) ℤ}

variable [∀ (X₁ X₂ : GradedObject ℤ (ModuleCat R)), GradedObject.HasTensor X₁ X₂]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).obj X)]
variable [∀ (X : ModuleCat R), PreservesColimit (Functor.empty.{0} (ModuleCat R))
  ((curriedTensor (ModuleCat R)).flip.obj X)]
variable [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
variable [∀ (X₁ X₂ X₃ : GradedObject ℤ (ModuleCat R)),
  GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

variable [MonObj A]

/-- Nilpotence of the augmentation ideal at the weakest `IsRedMul` level: some
lifted finite power `augIdealPowMap ε μbar h N` is zero. No
arbitrary-candidate associativity is assumed. -/
def IsAugIdealNilpotent
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) : Prop :=
  ∃ N, augIdealPowMap ε μbar h N = 0

/-- One-step upward propagation of vanishing through the canonical factor
triangle `augIdealPowFactor_triangle`. -/
theorem augIdealPowMap_succ_eq_zero
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    (hn : augIdealPowMap ε μbar h n = 0) :
    augIdealPowMap ε μbar h (n + 1) = 0 := by
  have htri := augIdealPowFactor_triangle ε μbar h n
  rw [hn, comp_zero] at htri
  exact htri.symm

/-- Vanishing at every stage past a nilpotence bound, by induction on the
excess over the bound. -/
theorem augIdealPowMap_eq_zero_of_le
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (N m : ℕ) (hle : N ≤ m)
    (hN : augIdealPowMap ε μbar h N = 0) :
    augIdealPowMap ε μbar h m = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simpa using hN
  | succ k ih =>
    exact augIdealPowMap_succ_eq_zero ε μbar h _ ih

/-- The stage projection is an isomorphism when its power map vanishes, by the
pinned `cokernel.π_of_zero` reuse. -/
theorem augIdealQuotientπ_isIso_of_powMap_eq_zero
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    (h0 : augIdealPowMap ε μbar h n = 0) :
    IsIso (augIdealQuotientπ ε μbar h n) :=
  cokernel.π_of_zero h0

/-- The adjacent quotient transition is an isomorphism when its power map
vanishes: successor vanishing follows from `augIdealPowMap_succ_eq_zero`, so
both projections are then isomorphisms, and the projection triangle
`augIdealQuotient_π_map` exhibits the transition as a factor of
isomorphisms. -/
theorem augIdealQuotientMap_isIso_of_powMap_eq_zero
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (n : ℕ)
    (h0 : augIdealPowMap ε μbar h n = 0) :
    IsIso (augIdealQuotientMap ε μbar h n) := by
  have h1 : augIdealPowMap ε μbar h (n + 1) = 0 :=
    augIdealPowMap_succ_eq_zero ε μbar h n h0
  have hf : IsIso (augIdealQuotientπ ε μbar h (n + 1)) :=
    augIdealQuotientπ_isIso_of_powMap_eq_zero ε μbar h (n + 1) h1
  have hh : IsIso (augIdealQuotientπ ε μbar h n) :=
    augIdealQuotientπ_isIso_of_powMap_eq_zero ε μbar h n h0
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ hf hh
    (augIdealQuotient_π_map ε μbar h n)

/-- The actual `ℕᵒᵖ` quotient tower is eventually constant to a nilpotence
bound: every map into the bound stage is a composite of adjacent-transition
isomorphisms. -/
theorem augIdealQuotientTower_isEventuallyConstantTo
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar) (N : ℕ)
    (hN : augIdealPowMap ε μbar h N = 0) :
    (augIdealQuotientTower ε μbar h).IsEventuallyConstantTo ⟨N⟩ := by
  have hvan : ∀ m, N ≤ m → augIdealPowMap ε μbar h m = 0 :=
    fun m hm => augIdealPowMap_eq_zero_of_le ε μbar h N m hm hN
  have hadj : ∀ n, N ≤ n → IsIso (augIdealQuotientMap ε μbar h n) := by
    intro n hn
    exact augIdealQuotientMap_isIso_of_powMap_eq_zero ε μbar h n
      (hvan n hn)
  have key : ∀ k, IsIso ((augIdealQuotientTower ε μbar h).map
      (homOfLE (Nat.le_add_right N k)).op) := by
    intro k
    induction k with
    | zero =>
      have h0 : (homOfLE (Nat.le_add_right N 0)).op = 𝟙 (⟨N⟩ : ℕᵒᵖ) :=
        Subsingleton.elim _ _
      rw [h0]
      infer_instance
    | succ k ih =>
      have hdecomp : (homOfLE (Nat.le_add_right N (k + 1))).op =
          (homOfLE (Nat.le_add_right (N + k) 1)).op ≫
            (homOfLE (Nat.le_add_right N k)).op :=
        Subsingleton.elim _ _
      rw [hdecomp, CategoryTheory.Functor.map_comp]
      have hadj' : IsIso ((augIdealQuotientTower ε μbar h).map
          (homOfLE (Nat.le_add_right (N + k) 1)).op) := by
        rw [augIdealQuotientTower_map_succ]
        exact hadj (N + k) (Nat.le_add_right N k)
      exact IsIso.comp_isIso' hadj' ih
  intro i f
  obtain ⟨m⟩ := i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (leOfHom f.unop)
  have hf : f = (homOfLE (Nat.le_add_right N k)).op := Subsingleton.elim _ _
  rw [hf]
  exact key k

/-- The canonical comparison into the adic completion is an isomorphism for a
nilpotent augmentation ideal: the tower is eventually constant to the
nilpotence bound, the bound-stage cone leg is an isomorphism, so the bound
cone is a limit cone, and limit uniqueness makes the comparison an
isomorphism. -/
theorem isAugIdealAdicallyComplete_of_nilpotent
    (ε : A ⟶ 𝟙_ (CochainComplex (ModuleCat R) ℤ))
    (μbar : HomologicalComplex.tensorObj A A ⟶ A)
    (h : IsRedMul ε μbar)
    [HasLimit (augIdealQuotientTower ε μbar h)]
    (hNil : IsAugIdealNilpotent ε μbar h) :
    IsAugIdealAdicallyComplete ε μbar h := by
  obtain ⟨N, hN⟩ := hNil
  have hev := augIdealQuotientTower_isEventuallyConstantTo ε μbar h N hN
  have hπN : IsIso ((augIdealAdicCone ε μbar h).π.app ⟨N⟩) := by
    rw [augIdealAdicCone_π]
    exact augIdealQuotientπ_isIso_of_powMap_eq_zero ε μbar h N hN
  have hlim : IsLimit (augIdealAdicCone ε μbar h) :=
    @Functor.IsEventuallyConstantTo.isLimitOfIsIso _ _ _ _ _ _ hev _
      (augIdealAdicCone ε μbar h) hπN
  exact (IsLimit.nonempty_isLimit_iff_isIso_lift
    (limit.isLimit (augIdealQuotientTower ε μbar h))).mp ⟨hlim⟩

end CochainComplex

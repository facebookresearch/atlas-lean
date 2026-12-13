/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SpectralSequence.InitialPageTower

/-!
# Incoming-boundary stabilization from initial first-coordinate support

Let S be a cohomological spectral sequence in an abelian category C, starting
on page r₀. If its initial terms vanish for p < a, that same bound holds on
every later page. The incoming differential at (p,q) therefore vanishes
when r > p-a. Its recursive boundary subobjects stabilize at offset
N = max(0,p-a-r₀+1), and their union is that same finite boundary subobject.
The comparison retains the original inclusions into the initial page.
For the infinite union, assume C is locally small and well-powered, with
wide pullbacks and coproducts in the morphism universe.
-/

@[expose] public noncomputable section

namespace CategoryTheory.SpectralSequence.InitialFirstCoordinateSupport

open CategoryTheory Limits HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C] {r₀ : ℤ}
  (S : SpectralSequence C (fun r => ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)) r₀)
  (a : ℤ)
  (hinitial : ∀ p q : ℤ, p < a → IsZero ((S.page r₀ le_rfl).X (p, q)))

include hinitial in
/-- The first-coordinate bound propagates through the actual page homology isomorphisms. -/
theorem isZero_page_of_lt (k : ℕ) (p q : ℤ) (hp : p < a) :
    IsZero ((S.page (r₀ + (k : ℤ)) (by omega)).X (p, q)) := by
  induction k with
  | zero => simpa only [Nat.cast_zero, add_zero] using hinitial p q hp
  | succ k ih =>
      have hH : IsZero ((S.page (r₀ + (k : ℤ)) (by omega)).homology (p, q)) :=
        (HomologicalComplex.ExactAt.of_isZero ih).isZero_homology
      exact hH.of_iso (S.iso (r₀ + (k : ℤ)) (r₀ + ((k + 1 : ℕ) : ℤ))
        (p, q) (by omega) (by omega)).symm

/-- The offset after which every incoming source lies below the initial support bound. -/
def incomingStabilityOffset (a r₀ p : ℤ) : ℕ := (p - a - r₀ + 1).toNat

variable (p q : ℤ)

local notation "N" => incomingStabilityOffset a r₀ p

include hinitial in
/-- Incoming vanishing follows from the original predecessor index and propagated support. -/
theorem incoming_eq_zero_after_offset (k : ℕ) (hk : N ≤ k) :
    ((S.page (r₀ + (k : ℤ)) (by omega)).sc (p, q)).f = 0 := by
  let r := r₀ + (k : ℤ)
  have hbound : p - a - r₀ + 1 ≤ (N : ℤ) := Int.le_toNat _
  have hprev : (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (p, q) =
      (p - r, q + r - 1) := by
    apply (ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev_eq'
    change (p - r, q + r - 1) + (r, 1 - r) = (p, q)
    ext <;> dsimp <;> omega
  have hz := isZero_page_of_lt S a hinitial k (p - r) (q + r - 1) (by dsimp [r]; omega)
  change (S.page r (by dsimp [r]; omega)).d
    ((ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)).prev (p, q)) (p, q) = 0
  rw [hprev]
  exact hz.eq_zero_of_src _

include hinitial in
/-- Successive finite boundary subobjects agree once the incoming support is exhausted. -/
theorem boundary_subobject_succ_eq (k : ℕ) (hk : N ≤ k) :
    initialPageBoundarySubobject S (p, q) k =
      initialPageBoundarySubobject S (p, q) (k + 1) :=
  initialPageBoundarySubobject_succ_eq_of_incoming_zero S (p, q) k
    (incoming_eq_zero_after_offset S a hinitial p q k hk)

include hinitial in
/-- Every later finite boundary is the boundary at the explicit support offset. -/
theorem boundary_subobject_eq_finite (k : ℕ) (hk : N ≤ k) :
    initialPageBoundarySubobject S (p, q) k = initialPageBoundarySubobject S (p, q) N := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction j with
  | zero => simp
  | succ j ih =>
      rw [Nat.add_succ, ← boundary_subobject_succ_eq S a hinitial p q (N + j) (by omega), ih]

variable [LocallySmall.{v} C] [WellPowered.{v} C]
  [HasWidePullbacks.{v} C] [HasCoproducts.{v} C]

include hinitial in
/-- The genuine boundary union is computed at the same finite support offset. -/
theorem boundariesInfinity_eq_finite :
    initialPageBoundariesInfinity S (p, q) = initialPageBoundarySubobject S (p, q) N := by
  change (⨆ k, initialPageBoundarySubobject S (p, q) k) = _
  apply le_antisymm
  · apply iSup_le
    intro k
    by_cases hk : N ≤ k
    · exact (boundary_subobject_eq_finite S a hinitial p q k hk).le
    · exact initialPageBoundarySubobject_monotone S (p, q) (by omega : k ≤ N)
  · exact le_iSup (fun k => initialPageBoundarySubobject S (p, q) k) N

/-- The finite-to-infinity boundary comparison uses the original subobject inclusions. -/
def finiteBoundaryInfinityIso :
    (initialPageBoundarySubobject S (p, q) N : C) ≅
      (initialPageBoundariesInfinity S (p, q) : C) :=
  Subobject.isoOfEq _ _ (boundariesInfinity_eq_finite S a hinitial p q).symm

@[reassoc]
theorem finiteBoundaryInfinityIso_hom_arrow :
    (finiteBoundaryInfinityIso S a hinitial p q).hom ≫
      (initialPageBoundariesInfinity S (p, q)).arrow =
        (initialPageBoundarySubobject S (p, q) N).arrow := by
  simp only [finiteBoundaryInfinityIso, Subobject.isoOfEq_hom, Subobject.ofLE_arrow]

@[reassoc]
theorem finiteBoundaryInfinityIso_inv_arrow :
    (finiteBoundaryInfinityIso S a hinitial p q).inv ≫
      (initialPageBoundarySubobject S (p, q) N).arrow =
        (initialPageBoundariesInfinity S (p, q)).arrow := by
  simp only [finiteBoundaryInfinityIso, Subobject.isoOfEq_inv, Subobject.ofLE_arrow]

/-- The earned boundary comparison commutes with integer scalar endomorphisms. -/
theorem finiteBoundaryInfinityIso_scalar (c : ℤ) :
    (c • 𝟙 (initialPageBoundarySubobject S (p, q) N : C)) ≫
      (finiteBoundaryInfinityIso S a hinitial p q).hom =
        (finiteBoundaryInfinityIso S a hinitial p q).hom ≫
          (c • 𝟙 (initialPageBoundariesInfinity S (p, q) : C)) := by
  simp only [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]

end CategoryTheory.SpectralSequence.InitialFirstCoordinateSupport

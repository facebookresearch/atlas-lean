/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/

module

public import MathlibExt.Algebra.Homology.FilteredDGPairing.Degreewise
public import MathlibExt.Algebra.Homology.TensorHomologyDesc

/-!
# Cocycle and boundary products of integer DG pairings

The degreewise cochain Leibniz equation sends two cocycles to a cocycle.
A boundary in the left input is the differential of the preceding-degree
product. A boundary in the right input is the differential of that
product multiplied by `(-1)ⁿ`. The integral sign squares to one, so both
products become zero in cohomology.

The existing tensor-cokernel descent therefore gives
`Hⁿ(K) ⊗ Hᵐ(L) ⟶ Hⁿ⁺ᵐ(M)`. No tensor complex need exist for this
construction: the DG component maps, native cycle kernels and tensor
preservation of the stated boundary coequalizers suffice. Coefficient
squares commute with cycle and cohomology products.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

namespace HomologicalComplex.DGCochainPairing.Degreewise

variable {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  {K L M : CochainComplex C ℤ} (P : Degreewise K L M)

/-- The raw component product of two cocycles is a cocycle. -/
theorem cycles_raw_d (n m k : ℤ) (hnm : n + m = k) :
    (K.iCycles n ⊗ₘ L.iCycles m) ≫ P.pairAt n m k hnm ≫ M.d k (k + 1) = 0 := by
  have hL : (K.iCycles n ⊗ₘ L.iCycles m) ≫
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m)) = 0 := by
    rw [tensorHom_comp_tensorHom, K.iCycles_d, Category.comp_id, MonoidalPreadditive.zero_tensor]
  have hR : (K.iCycles n ⊗ₘ L.iCycles m) ≫
      (𝟙 (K.X n) ⊗ₘ L.d m (m + 1)) = 0 := by
    rw [tensorHom_comp_tensorHom, L.iCycles_d, Category.comp_id, MonoidalPreadditive.tensor_zero]
  calc
    _ = ((K.iCycles n ⊗ₘ L.iCycles m) ≫ (K.d n (n + 1) ⊗ₘ 𝟙 (L.X m))) ≫
        P.pairAt (n + 1) m (k + 1) (by omega) +
      (n.negOnePow : ℤ) •
        (((K.iCycles n ⊗ₘ L.iCycles m) ≫ (𝟙 (K.X n) ⊗ₘ L.d m (m + 1))) ≫
          P.pairAt n (m + 1) (k + 1) (by omega)) := by
      rw [P.pairAt_leibniz]
      simp only [Preadditive.comp_add, Preadditive.comp_zsmul, Category.assoc]
    _ = 0 := by
      rw [hL, hR]
      simp only [zero_comp, smul_zero, add_zero]

/-- Lift the component cocycle product through the native output cycle kernel. -/
def cycleProductAt (n m k : ℤ) (hnm : n + m = k) :
    K.cycles n ⊗ L.cycles m ⟶ M.cycles k :=
  M.liftCycles ((K.iCycles n ⊗ₘ L.iCycles m) ≫ P.pairAt n m k hnm) (k + 1)
    ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel k (k + 1) from rfl))
    (P.cycles_raw_d n m k hnm)

/-- The constructed cycle product has the literal original component map under inclusion. -/
@[reassoc (attr := simp)]
theorem cycleProductAt_i (n m k : ℤ) (hnm : n + m = k) :
    P.cycleProductAt n m k hnm ≫ M.iCycles k =
      (K.iCycles n ⊗ₘ L.iCycles m) ≫ P.pairAt n m k hnm :=
  M.liftCycles_i _ _ _ _

/-- A preceding-degree representative for multiplication by a left boundary. -/
def leftBoundaryRepresentative (n m k : ℤ) (hnm : n + m = k) :
    K.X (n - 1) ⊗ L.cycles m ⟶ M.X (k - 1) :=
  (𝟙 (K.X (n - 1)) ⊗ₘ L.iCycles m) ≫ P.pairAt (n - 1) m (k - 1) (by omega)

/-- The differential of the preceding-degree representative is the left boundary product. -/
@[reassoc]
theorem leftBoundaryRepresentative_d (n m k : ℤ) (hnm : n + m = k) :
    P.leftBoundaryRepresentative n m k hnm ≫ M.d (k - 1) k =
      (K.d (n - 1) n ⊗ₘ L.iCycles m) ≫ P.pairAt n m k hnm := by
  have h := P.pairAt_leibniz (n - 1) m (k - 1) (by omega)
  simp only [sub_add_cancel] at h
  have ht : (𝟙 (K.X (n - 1)) ⊗ₘ L.iCycles m) ≫
      (K.d (n - 1) n ⊗ₘ 𝟙 (L.X m)) = K.d (n - 1) n ⊗ₘ L.iCycles m := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  have hz : (𝟙 (K.X (n - 1)) ⊗ₘ L.iCycles m) ≫
      (𝟙 (K.X (n - 1)) ⊗ₘ L.d m (m + 1)) = 0 := by
    rw [tensorHom_comp_tensorHom, Category.id_comp, L.iCycles_d, MonoidalPreadditive.tensor_zero]
  dsimp only [leftBoundaryRepresentative]
  calc
    _ = ((𝟙 (K.X (n - 1)) ⊗ₘ L.iCycles m) ≫
          (K.d (n - 1) n ⊗ₘ 𝟙 (L.X m))) ≫ P.pairAt n m k hnm +
        ((n - 1).negOnePow : ℤ) •
          (((𝟙 (K.X (n - 1)) ⊗ₘ L.iCycles m) ≫
            (𝟙 (K.X (n - 1)) ⊗ₘ L.d m (m + 1))) ≫
              P.pairAt (n - 1) (m + 1) k (by omega)) := by
      rw [h]
      simp only [Preadditive.comp_add, Preadditive.comp_zsmul, Category.assoc]
    _ = _ := by
      rw [ht, hz]
      simp only [zero_comp, smul_zero, add_zero]

/-- Applying the integral Koszul coefficient twice is the identity on a morphism. -/
theorem negOnePow_smul_twice {A B : C} (n : ℤ) (f : A ⟶ B) :
    (n.negOnePow : ℤ) • ((n.negOnePow : ℤ) • f) = f := by
  have hu : n.negOnePow * n.negOnePow = 1 := by
    rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]
  have hz := congrArg (fun z : ℤˣ => (z : ℤ)) hu
  change (n.negOnePow : ℤ) * (n.negOnePow : ℤ) = 1 at hz
  rw [smul_smul, hz, one_smul]

/-- The right-boundary representative includes precisely the coefficient `(-1)ⁿ`. -/
def rightBoundaryRepresentative (n m k : ℤ) (hnm : n + m = k) :
    K.cycles n ⊗ L.X (m - 1) ⟶ M.X (k - 1) :=
  (n.negOnePow : ℤ) •
    ((K.iCycles n ⊗ₘ 𝟙 (L.X (m - 1))) ≫ P.pairAt n (m - 1) (k - 1) (by omega))

/-- The signed preceding-degree representative has differential equal to the right boundary product. -/
@[reassoc]
theorem rightBoundaryRepresentative_d (n m k : ℤ) (hnm : n + m = k) :
    P.rightBoundaryRepresentative n m k hnm ≫ M.d (k - 1) k =
      (K.iCycles n ⊗ₘ L.d (m - 1) m) ≫ P.pairAt n m k hnm := by
  have h := P.pairAt_leibniz n (m - 1) (k - 1) (by omega)
  simp only [sub_add_cancel] at h
  have hz : (K.iCycles n ⊗ₘ 𝟙 (L.X (m - 1))) ≫
      (K.d n (n + 1) ⊗ₘ 𝟙 (L.X (m - 1))) = 0 := by
    rw [tensorHom_comp_tensorHom, K.iCycles_d, Category.id_comp, MonoidalPreadditive.zero_tensor]
  have ht : (K.iCycles n ⊗ₘ 𝟙 (L.X (m - 1))) ≫
      (𝟙 (K.X n) ⊗ₘ L.d (m - 1) m) = K.iCycles n ⊗ₘ L.d (m - 1) m := by
    rw [tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  have hc : ((K.iCycles n ⊗ₘ 𝟙 (L.X (m - 1))) ≫
      P.pairAt n (m - 1) (k - 1) (by omega)) ≫ M.d (k - 1) k =
      (n.negOnePow : ℤ) •
        ((K.iCycles n ⊗ₘ L.d (m - 1) m) ≫ P.pairAt n m k hnm) := by
    rw [Category.assoc, h, Preadditive.comp_add, Preadditive.comp_zsmul]
    rw [← Category.assoc, hz, zero_comp, zero_add, ← Category.assoc, ht]
  dsimp only [rightBoundaryRepresentative]
  rw [Preadditive.zsmul_comp, hc, negOnePow_smul_twice]

/-- A left boundary product is a native output boundary, with its actual representative. -/
@[reassoc]
theorem cycleProductAt_left_boundary (n m k : ℤ) (hnm : n + m = k) :
    (K.toCycles (n - 1) n ⊗ₘ 𝟙 (L.cycles m)) ≫ P.cycleProductAt n m k hnm =
      P.leftBoundaryRepresentative n m k hnm ≫ M.toCycles (k - 1) k := by
  apply (cancel_mono (M.iCycles k)).1
  rw [Category.assoc, cycleProductAt_i, tensorHom_comp_tensorHom_assoc,
    K.toCycles_i, Category.id_comp, Category.assoc, M.toCycles_i]
  exact (P.leftBoundaryRepresentative_d n m k hnm).symm

/-- A right boundary product is the native boundary of its signed representative. -/
@[reassoc]
theorem cycleProductAt_right_boundary (n m k : ℤ) (hnm : n + m = k) :
    (𝟙 (K.cycles n) ⊗ₘ L.toCycles (m - 1) m) ≫ P.cycleProductAt n m k hnm =
      P.rightBoundaryRepresentative n m k hnm ≫ M.toCycles (k - 1) k := by
  apply (cancel_mono (M.iCycles k)).1
  rw [Category.assoc, cycleProductAt_i, tensorHom_comp_tensorHom_assoc,
    L.toCycles_i, Category.id_comp, Category.assoc, M.toCycles_i]
  exact (P.rightBoundaryRepresentative_d n m k hnm).symm

/-- The actual left-boundary product has zero output cohomology class. -/
@[reassoc]
theorem cycleProductAt_left_boundary_zero (n m k : ℤ) (hnm : n + m = k) :
    (K.toCycles (n - 1) n ⊗ₘ 𝟙 (L.cycles m)) ≫ P.cycleProductAt n m k hnm ≫
      M.homologyπ k = 0 := by
  rw [← Category.assoc, cycleProductAt_left_boundary, Category.assoc,
    M.toCycles_comp_homologyπ, comp_zero]

/-- The actual right-boundary product has zero output cohomology class. -/
@[reassoc]
theorem cycleProductAt_right_boundary_zero (n m k : ℤ) (hnm : n + m = k) :
    (𝟙 (K.cycles n) ⊗ₘ L.toCycles (m - 1) m) ≫ P.cycleProductAt n m k hnm ≫
      M.homologyπ k = 0 := by
  rw [← Category.assoc, cycleProductAt_right_boundary, Category.assoc,
    M.toCycles_comp_homologyπ, comp_zero]

section CohomologyDescent

variable [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorLeft A)]
  [∀ A : C, PreservesColimitsOfShape WalkingParallelPair (tensorRight A)]

/-- Descend the earned cocycle product through the native tensor-cokernel presentation. -/
def homologyProductAt (n m k : ℤ) (hnm : n + m = k) :
    K.homology n ⊗ L.homology m ⟶ M.homology k :=
  HomologicalComplex.tensorHomologyDesc K (n - 1) n
    ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (n - 1) n by
      change (n - 1) + 1 = n
      omega)) L (m - 1) m
    ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (m - 1) m by
      change (m - 1) + 1 = m
      omega)) (P.cycleProductAt n m k hnm ≫ M.homologyπ k) (by
        apply coprod.hom_ext
        · rw [coprod.inl_desc_assoc]
          simpa only [tensorHom_id] using P.cycleProductAt_left_boundary_zero n m k hnm
        · rw [coprod.inr_desc_assoc]
          simpa only [id_tensorHom] using P.cycleProductAt_right_boundary_zero n m k hnm)

/-- The descended product reads out the class of the original cocycle product. -/
@[reassoc (attr := simp)]
theorem homologyProductAt_π (n m k : ℤ) (hnm : n + m = k) :
    (K.homologyπ n ⊗ₘ L.homologyπ m) ≫ P.homologyProductAt n m k hnm =
      P.cycleProductAt n m k hnm ≫ M.homologyπ k :=
  HomologicalComplex.tensor_homologyπ_comp_tensorHomologyDesc _ _ _ _ _ _ _ _ _ _

variable {K' L' M' : CochainComplex C ℤ} (Q : Degreewise K' L' M')
  {f : K ⟶ K'} {g : L ⟶ L'} {h : M ⟶ M'}

variable {P Q}

/-- Coefficient-map compatibility on DG components gives the native cycle-product square. -/
@[reassoc]
theorem Compatible.cycleProductAt (hP : P.Compatible Q f g h)
    (n m k : ℤ) (hnm : n + m = k) :
    (HomologicalComplex.cyclesMap f n ⊗ₘ HomologicalComplex.cyclesMap g m) ≫
        Q.cycleProductAt n m k hnm =
      P.cycleProductAt n m k hnm ≫ HomologicalComplex.cyclesMap h k := by
  apply (cancel_mono (M'.iCycles k)).1
  rw [Category.assoc, cycleProductAt_i, tensorHom_comp_tensorHom_assoc,
    HomologicalComplex.cyclesMap_i, HomologicalComplex.cyclesMap_i,
    ← tensorHom_comp_tensorHom_assoc, hP.pairAt n m k hnm]
  simp only [Category.assoc, HomologicalComplex.cyclesMap_i, cycleProductAt_i_assoc]

/-- Coefficient-map compatibility descends to the three cohomology maps. -/
@[reassoc]
theorem Compatible.homologyProductAt (hP : P.Compatible Q f g h)
    (n m k : ℤ) (hnm : n + m = k) :
    (HomologicalComplex.homologyMap f n ⊗ₘ HomologicalComplex.homologyMap g m) ≫
        Q.homologyProductAt n m k hnm =
      P.homologyProductAt n m k hnm ≫ HomologicalComplex.homologyMap h k := by
  apply HomologicalComplex.tensor_homologyπ_hom_ext K (n - 1) n
    ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (n - 1) n by
      change (n - 1) + 1 = n
      omega)) L (m - 1) m
    ((ComplexShape.up ℤ).prev_eq' (show (ComplexShape.up ℤ).Rel (m - 1) m by
      change (m - 1) + 1 = m
      omega))
  rw [tensorHom_comp_tensorHom_assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.homologyπ_naturality, ← tensorHom_comp_tensorHom_assoc,
    homologyProductAt_π]
  rw [← Category.assoc, hP.cycleProductAt n m k hnm, Category.assoc]
  simp only [← HomologicalComplex.homologyπ_naturality, Category.assoc,
    homologyProductAt_π_assoc]

end CohomologyDescent
end HomologicalComplex.DGCochainPairing.Degreewise

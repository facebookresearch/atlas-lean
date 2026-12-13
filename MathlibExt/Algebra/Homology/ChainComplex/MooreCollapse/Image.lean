/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.MooreCollapse.Mixed
import Mathlib.Tactic

/-!
# Reading the surviving cells after the collapse
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped MonoidalCategory TensorProduct
namespace ChainComplex.MooreCollapse
local notation "Z" => ModuleCat.of ℤ ℤ
variable (m n : ℕ)

-- A single nonzero first degree makes the bidegree projection an isomorphism.
private def slice (L : ChainComplex (ModuleCat ℤ) ℕ) (q k : ℕ) (e : n + 1 + q = k) :
    (tensorObj (sphere n) L).X k ≅ ((sphere n).X (n+1) ⊗ L.X q : ModuleCat ℤ) := by
  subst k
  let π := tensorComponentProjection (sphere n) L (n + 1) q
  let ι := ιTensorObj (sphere n) L (n + 1) q _ rfl
  refine ⟨π, ι, ?_, tensorComponentProjection_ι ..⟩
  apply mapBifunctor.hom_ext (F := MonoidalCategory.curriedTensor _) (K₁ := sphere n) (K₂ := L)
    (c := .down ℕ)
  intro i j hij; change i + j = n + 1 + q at hij
  change ιTensorObj _ _ i j _ hij ≫ π ≫ ι = _
  by_cases h : i = n+1
  · subst i; obtain rfl := Nat.add_left_cancel hij
    rw [← Category.assoc, tensorComponentProjection_ι, Category.id_comp, Category.comp_id]
  · have zero : IsZero ((sphere n).X i) := isZero_single_obj_X _ _ _ _ h
    apply ModuleCat.hom_ext; apply TensorProduct.ext'; intro x y
    rw [(ModuleCat.isZero_iff_subsingleton.mp zero).elim x 0, TensorProduct.zero_tmul,
      map_zero, map_zero]

private def readIso (q k : ℕ) (e : n + 1 + q = k) (v : (moore m n).X q ≅ Z) :
    (landing m n).X k ≅ Z :=
  slice n (moore m n) q k e ≪≫ ((pole n) ⊗ᵢ v) ≪≫ λ_ Z

private lemma read_inv (q k : ℕ) (e : n + 1 + q = k) (v : (moore m n).X q ≅ Z) :
    (readIso m n q k e v).inv (1 : ℤ) =
      productCell (K := sphere n) (L := moore m n) (n+1) q k e (point n) (v.inv 1) := by
  subst k; rfl

private def leftIso := readIso m n n (degree n) (by unfold degree; omega) (lo m n)
private def topIso := readIso m n (n+1) (degree n+1) (by unfold degree; omega) (hi m n)

lemma image_spans (x : (landing m n).X (degree n)) : ∃ a : ℤ, a • imageCell m n = x := by
  let e := leftIso m n
  have h : e.inv 1 = imageCell m n := read_inv ..
  refine ⟨e.hom x, ?_⟩; rw [← h]
  exact (map_zsmul e.inv.hom (e.hom x : ℤ) (1 : ℤ)).symm.trans
    ((congrArg e.inv (zsmul_one _)).trans (e.toLinearEquiv.symm_apply_apply _))

lemma image_faithful {a b : ℤ} (h : a • imageCell m n = b • imageCell m n) : a = b := by
  let e := leftIso m n
  have h₁ : e.inv 1 = imageCell m n := read_inv ..
  have hx : e.hom (imageCell m n) = 1 := h₁ ▸ e.toLinearEquiv.apply_symm_apply 1
  have eq := congrArg e.hom.hom h
  rw [map_zsmul, map_zsmul] at eq
  change a • e.hom (imageCell m n) = b • e.hom (imageCell m n) at eq
  simpa only [hx, zsmul_one, Int.cast_id] using eq

lemma imageTop_spans (x : (landing m n).X (degree n + 1)) : ∃ a : ℤ, a • imageTop m n = x := by
  let e := topIso m n
  have h : e.inv 1 = imageTop m n := read_inv ..
  refine ⟨e.hom x, ?_⟩; rw [← h]
  exact (map_zsmul e.inv.hom (e.hom x : ℤ) (1 : ℤ)).symm.trans
    ((congrArg e.inv (zsmul_one _)).trans (e.toLinearEquiv.symm_apply_apply _))

/-- **Collapsing the first Moore factor sends the mixed cycle to the sphere–Moore cell.**
The upper–lower tensor survives the collapse with coefficient one, while the lower–upper
tensor is killed. Thus the mixed chain maps to the product of the sphere generator with the
lower Moore generator; the top square maps to the product with the upper Moore generator.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 3, printed p. 280. The marked chain formulas are derived here with the tensor
sign on printed p. 273; the cellular interpretation uses positive lower degree. -/
lemma mixed_image : (induced m n).f (degree n) (mixed m n) = imageCell m n := by
  change ((induced m n).f _).hom (_ + sign n • _) = _
  rw [map_add, map_zsmul, cell_map, cell_map, collapse_high, collapse_low, cell_zero_left,
    zsmul_zero, add_zero]; rfl

lemma top_image : (induced m n).f (degree n + 1) (topCell m n) = imageTop m n := by
  rw [cell_map, collapse_high]; rfl

lemma imageTop_d : (landing m n).d (degree n + 1) (degree n) (imageTop m n) =
    (sign n * m) • imageCell m n := by
  rw [← top_image]
  have h := ConcreteCategory.congr_hom ((induced m n).comm (degree n + 1) (degree n)) (topCell m n)
  apply h.trans
  change ((induced m n).f _).hom ((square m n).d _ _ (topCell m n)) = _
  rw [top_d, map_zsmul, mixed_image]

end ChainComplex.MooreCollapse

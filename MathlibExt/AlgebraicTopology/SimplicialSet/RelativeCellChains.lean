/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst

/-! # Relative simplicial chains in coordinates

Degreewise coordinates and the chain identities for a simplex whose faces lift to the subobject.
-/

public noncomputable section
open CategoryTheory Limits Opposite HomologicalComplex Preadditive
open scoped Simplicial
universe u v w
namespace SSetPair
variable (P : SSetPair.{u}) {C : Type w} [Category.{v} C] [Preadditive C]
  [HasCoproducts.{u} C] (R : C)

-- Degreewise coproduct over simplices outside the subobject.
def outsideChainIso (k : ℕ) : (P.chainComplex R).X k ≅
    ∐ fun _ : ((Set.range (P.hom.app (op ⦋k⦌)))ᶜ : Set _) ↦ R :=
  (P.isColimitCokernelCoforkChainComplexX R k).coconePointUniqueUpToIso
    (isColimitSigmaConstCokernelCofork R (P.hom.app (op ⦋k⦌)))

lemma quotient_outsideChainIso (k : ℕ) : (P.chainComplexπ R).f k ≫ (P.outsideChainIso R k).hom =
    (sigmaConstCokernelCofork R (P.hom.app (op ⦋k⦌))).π :=
  (P.isColimitCokernelCoforkChainComplexX R k).comp_coconePointUniqueUpToIso_hom
    (isColimitSigmaConstCokernelCofork R (P.hom.app (op ⦋k⦌))) WalkingParallelPair.one

lemma isZero_chainX_of_surjective (k : ℕ)
    (h : Function.Surjective (P.hom.app (op ⦋k⦌))) : IsZero ((P.chainComplex R).X k) := by
  let f := P.hom.app (op ⦋k⦌)
  have : IsIso f := (isIso_iff_bijective f).mpr ⟨(mono_iff_injective f).mp inferInstance, h⟩
  have : Epi ((SSet.chainComplexMap P.hom R).f k) :=
    inferInstanceAs (Epi ((sigmaConst.obj R).map f))
  exact CokernelCofork.IsColimit.isZero_of_epi (P.isColimitCokernelCoforkChainComplexX R k)

-- The alternating sum of a specified lift of each face.
abbrev liftedFaceSum {n : ℕ} (s : Fin (n + 2) → P.left _⦋n⦌) : R ⟶ (P.left.chainComplex R).X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • P.left.ιChainComplex (s i)

lemma liftedFaceSum_incl {n : ℕ} (x : P.right _⦋n + 1⦌) (s : Fin (n + 2) → P.left _⦋n⦌)
    (hs : ∀ i, P.hom.app _ (s i) = P.right.δ i x) :
    P.liftedFaceSum R s ≫ (SSet.chainComplexMap P.hom R).f n =
      P.right.ιChainComplex x ≫ (P.right.chainComplex R).d (n + 1) n := by
  rw [SSet.ιChainComplex_d, liftedFaceSum, sum_comp]
  apply Finset.sum_congr rfl; intro i _
  rw [zsmul_comp, SSet.ι_chainComplexMap_f, hs]; rfl

lemma liftedFaceSum_d {n : ℕ} (x : P.right _⦋n + 1⦌) (s : Fin (n + 2) → P.left _⦋n⦌)
    (hs : ∀ i, P.hom.app _ (s i) = P.right.δ i x) :
    P.liftedFaceSum R s ≫ (P.left.chainComplex R).d n ((ComplexShape.down ℕ).next n) = 0 := by
  let f := SSet.chainComplexMap P.hom R
  apply (cancel_mono (f.f _)).mp
  erw [zero_comp, Category.assoc, ← f.comm, ← Category.assoc, P.liftedFaceSum_incl R x s hs,
    Category.assoc, d_comp_d, comp_zero]

end SSetPair

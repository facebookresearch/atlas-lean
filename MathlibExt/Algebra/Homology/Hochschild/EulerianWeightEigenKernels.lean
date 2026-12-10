/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.EulerianConnesHomology
public import MathlibExt.CategoryTheory.Linear.GeneralizedEigenKernel

/-!
# Eulerian weight operators and native eigen-kernel transport

The finite sum of the degree-`n` Eulerian homology projectors, weighted by their indices,
defines an actual endomorphism of normalized Hochschild homology. The existing Connes
projector equations give `B ≫ T = T ≫ B + B`; consequently the native eigen-kernel at
eigenvalue `r` maps to the native eigen-kernel at `r + 1`, for every exponent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators

universe u v

namespace ModuleCat.Algebra.Hochschild.Symmetric

variable (k : Type u) [CommRing k] [Algebra ℚ k]
  (A : Type v) [CommRing A] [Algebra k A]

/-- Completeness of the actual normalized Eulerian homology projectors in one degree. -/
theorem normalizedEulerianHomologyProjector_sum (n : ℕ) :
    (∑ i : Fin (n + 1), normalizedEulerianHomologyProjector k A A n i.val) =
      𝟙 ((normalizedChainComplex k A A).homology n) := by
  let K := normalizedChainComplex k A A
  have hCycles : (∑ i : Fin (n + 1),
      HomologicalComplex.cyclesMap (normalizedEulerianChainMap k A A i.val) n) =
      𝟙 (K.cycles n) := by
    apply (cancel_mono (K.iCycles n)).1
    simp only [Preadditive.sum_comp, HomologicalComplex.cyclesMap_i, Category.id_comp]
    rw [← Preadditive.comp_sum, normalizedEulerianChainMap_sum]
    simp
  apply (cancel_epi (K.homologyπ n)).1
  simp only [Preadditive.comp_sum, normalizedEulerianHomologyProjector,
    HomologicalComplex.homologyπ_naturality, Category.comp_id]
  rw [← Preadditive.sum_comp, hCycles]
  simp

/-- The Eulerian weight endomorphism of the actual normalized homology object. -/
def normalizedEulerianHomologyWeight (n : ℕ) : End ((normalizedChainComplex k A A).homology n) :=
  End.of (∑ i : Fin (n + 1), (i.val : k) • normalizedEulerianHomologyProjector k A A n i.val)

/-- Its underlying morphism is the finite weighted projector sum. -/
theorem normalizedEulerianHomologyWeight_asHom (n : ℕ) :
    (normalizedEulerianHomologyWeight k A n).asHom =
      ∑ i : Fin (n + 1), (i.val : k) • normalizedEulerianHomologyProjector k A A n i.val := rfl

/-- Connes boundary raises the Eulerian weight operator by one.

The relation is derived from the old projector shift and finite completeness equations. -/
theorem normalizedEulerianHomologyWeight_connes (n : ℕ) :
    regularNormalizedConnesHomology k A n ≫
        (normalizedEulerianHomologyWeight k A (n + 1)).asHom =
      (normalizedEulerianHomologyWeight k A n).asHom ≫
        regularNormalizedConnesHomology k A n + regularNormalizedConnesHomology k A n := by
  let B := regularNormalizedConnesHomology k A n
  have hSum : (∑ i : Fin (n + 1),
      normalizedEulerianHomologyProjector k A A n i.val ≫ B) = B := by
    rw [← Preadditive.sum_comp, normalizedEulerianHomologyProjector_sum]
    simp
  change B ≫ (∑ j : Fin (n + 2),
      (j.val : k) • normalizedEulerianHomologyProjector k A A (n + 1) j.val) = _
  rw [Preadditive.comp_sum, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.cast_zero, zero_smul, comp_zero, zero_add, Fin.val_succ,
    CategoryTheory.Linear.comp_smul]
  simp_rw [← normalizedEulerianHomology_connes_shift k A n]
  simp only [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
  rw [Finset.sum_add_distrib, hSum]
  simp only [normalizedEulerianHomologyWeight_asHom, Preadditive.sum_comp,
    CategoryTheory.Linear.smul_comp]

/-- The earned affine intertwining relation for the actual Connes homology morphism. -/
theorem normalizedEulerianConnes_affineIntertwines (n : ℕ) :
    CategoryTheory.Linear.AffineIntertwines (regularNormalizedConnesHomology k A n)
      (normalizedEulerianHomologyWeight k A n)
      (normalizedEulerianHomologyWeight k A (n + 1)) (1 : k) 1 := by
  simpa [CategoryTheory.Linear.AffineIntertwines] using
    normalizedEulerianHomologyWeight_connes k A n

/-- All shifted powers retain the translation by one, not just the ordinary eigenspace. -/
theorem normalizedEulerianConnes_shift_pow (n : ℕ) (r : k) (q : ℕ) :
    regularNormalizedConnesHomology k A n ≫
        ((normalizedEulerianHomologyWeight k A (n + 1) - (r + 1) • 1) ^ q).asHom =
      ((normalizedEulerianHomologyWeight k A n - r • 1) ^ q).asHom ≫
        regularNormalizedConnesHomology k A n := by
  simpa using (normalizedEulerianConnes_affineIntertwines k A n).shift_pow r q

/-- Connes boundary on native generalized eigen-kernels of the Eulerian weight operators. -/
def normalizedEulerianConnesEigenKernel (n : ℕ) (r : k) (q : ℕ) :
    CategoryTheory.Linear.generalizedEigenKernel (normalizedEulerianHomologyWeight k A n) r q ⟶
      CategoryTheory.Linear.generalizedEigenKernel
        (normalizedEulerianHomologyWeight k A (n + 1)) (r + 1) q := by
  exact (normalizedEulerianConnes_affineIntertwines k A n).kernelMap r q ≫
    (kernelIsoOfEq (congrArg (fun s : k =>
      ((normalizedEulerianHomologyWeight k A (n + 1) - s • 1) ^ q).asHom)
      (show (1 : k) * r + 1 = r + 1 by rw [one_mul]))).hom

/-- The restriction has the same actual Connes map on the ambient homology objects. -/
@[reassoc (attr := simp)]
theorem normalizedEulerianConnesEigenKernel_ι (n : ℕ) (r : k) (q : ℕ) :
    normalizedEulerianConnesEigenKernel k A n r q ≫
        kernel.ι ((normalizedEulerianHomologyWeight k A (n + 1) - (r + 1) • 1) ^ q).asHom =
      kernel.ι ((normalizedEulerianHomologyWeight k A n - r • 1) ^ q).asHom ≫
        regularNormalizedConnesHomology k A n := by
  dsimp only [normalizedEulerianConnesEigenKernel]
  rw [Category.assoc, kernelIsoOfEq_hom_comp_ι]
  exact (normalizedEulerianConnes_affineIntertwines k A n).kernelMap_ι r q

/-- Consecutive native restrictions compose to zero because the original Connes maps do. -/
theorem normalizedEulerianConnesEigenKernel_square (n : ℕ) (r : k) (q : ℕ) :
    normalizedEulerianConnesEigenKernel k A n r q ≫
      normalizedEulerianConnesEigenKernel k A (n + 1) (r + 1) q = 0 := by
  apply (cancel_mono
    (kernel.ι ((normalizedEulerianHomologyWeight k A (n + 2) - ((r + 1) + 1) • 1) ^ q).asHom)).1
  simp only [Category.assoc, normalizedEulerianConnesEigenKernel_ι,
    normalizedEulerianConnesEigenKernel_ι_assoc]
  rw [regularNormalizedConnesHomology_square]
  simp

end ModuleCat.Algebra.Hochschild.Symmetric

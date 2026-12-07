/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.NormalizedContraction
public import MathlibExt.Algebra.Homology.Hochschild.RegularConnesDerivedCoefficients

/-!
# The all-degree Cartan identity on the actual normalized mixed model

The common-carrier adapter reuses the existing regular Hochschild
isomorphism and normalization homotopy equivalence. Its hom components
are the actual normalization projections, earning the b/q join.

The normalized B, contraction and higher E are the constructed
coefficient-quotient maps. Native normalization gives the mixed
relations and the full Cartan identity directly on normalized chains.
The common-carrier universe condition is exactly the existing
comparison interface; the raw and projected identities remain general.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

universe u v

namespace ModuleCat.Algebra.Hochschild.Cartan.NormalizedCartan

variable (k : Type u) [CommRing k]
  (A : Type (max u v)) [CommRing A] [Algebra k A]

local notation "C" => ModuleCat.{max u v} k
local notation "K" => Symmetric.normalizedChainComplex k A A

/-- The actual canonical chain-map join is the existing normalization comparison. -/
def normalizationChainMap : NonUnital.bComplex k A ⟶ K :=
  (GroundCyclic.regularNormalizationEquiv k A).hom

/-- The existing comparison has the actual ordinary normalization map in every degree. -/
@[simp]
theorem normalizationChainMap_f (n : ℕ) :
    (normalizationChainMap k A).f n = normalization k A n := by
  dsimp only [normalizationChainMap, GroundCyclic.regularNormalizationEquiv,
    HomotopyEquiv.trans, HomotopyEquiv.ofIso]
  simp only [HomologicalComplex.comp_f, GroundCyclic.regularHochschildIso_hom_f,
    Symmetric.normalizationHomotopyEquiv_hom, Category.id_comp]
  rfl

/-- The native b/q join is earned by that actual chain map. -/
@[reassoc]
theorem normalization_boundary (n : ℕ) :
    normalization k A (n + 1) ≫ K.d (n + 1) n =
      (NonUnital.bComplex k A).d (n + 1) n ≫ normalization k A n := by
  simpa only [normalizationChainMap_f] using (normalizationChainMap k A).comm (n + 1) n

/-- The actual normalized B and the existing normalized Hochschild differential form a mixed complex. -/
def mixed : MixedComplex C where
  underlying := K
  B n := FullNormalization.normalizedBoundaryB k A n
  B_sq n := by
    apply (cancel_epi (normalization k A n)).1
    rw [← Category.assoc, FullNormalization.normalization_B, Category.assoc,
      FullNormalization.normalization_B, ← Category.assoc, NonUnital.connesBoundary_square]
    simp only [CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
  B_b_zero := by
    apply (cancel_epi (normalization k A 0)).1
    rw [← Category.assoc, FullNormalization.normalization_B, Category.assoc,
      normalization_boundary, ← Category.assoc, NonUnital.connesBoundary_comp_d_zero]
    simp only [CategoryTheory.Limits.zero_comp, CategoryTheory.Limits.comp_zero]
  anticomm n := by
    apply (cancel_epi (normalization k A (n + 1))).1
    rw [comp_add, ← Category.assoc, FullNormalization.normalization_B,
      Category.assoc, normalization_boundary, ← Category.assoc, normalization_boundary,
      Category.assoc, FullNormalization.normalization_B]
    have h := congrArg (fun f => f ≫ normalization k A (n + 1))
      (NonUnital.connesBoundary_mixed k A n)
    simpa only [add_comp, Category.assoc, CategoryTheory.Limits.zero_comp,
      CategoryTheory.Limits.comp_zero] using h

/-- The full normalized Cartan graded-commutator sum uses the native differential and the actual descended maps. -/
def sum (D : Derivation k A A) : ∀ n : ℕ, K.X n ⟶ K.X n
  | 0 => (mixed k A).B 0 ≫ normalizedContraction k A D 0 +
      FullNormalization.normalizedHigherHomotopy k A D 0 ≫ K.d 1 0
  | n + 1 => (mixed k A).B (n + 1) ≫ normalizedContraction k A D (n + 1) +
      normalizedContraction k A D n ≫ (mixed k A).B n +
      FullNormalization.normalizedHigherHomotopy k A D (n + 1) ≫ K.d (n + 2) (n + 1) +
      K.d (n + 1) n ≫ FullNormalization.normalizedHigherHomotopy k A D n

/-- The normalized Cartan sum is the actual descent of the complete raw sum. -/
@[reassoc]
theorem normalization_sum (D : Derivation k A A) (n : ℕ) :
    normalization k A n ≫ sum k A D n =
      GeneralCartan.sum k A D n ≫ normalization k A n := by
  cases n with
  | zero =>
      simp only [sum, GeneralCartan.sum, mixed, comp_add, add_comp, Category.assoc]
      rw [← Category.assoc, FullNormalization.normalization_B, Category.assoc,
        normalization_contraction, ← Category.assoc,
        FullNormalization.normalization_higherHomotopy, Category.assoc, normalization_boundary]
      simp only [Category.assoc]
  | succ n =>
      simp only [sum, GeneralCartan.sum, mixed, comp_add, add_comp, Category.assoc]
      rw [← Category.assoc, FullNormalization.normalization_B, Category.assoc,
        normalization_contraction]
      rw [← Category.assoc, normalization_contraction, Category.assoc,
        FullNormalization.normalization_B]
      rw [← Category.assoc, FullNormalization.normalization_higherHomotopy,
        Category.assoc, normalization_boundary]
      rw [← Category.assoc, normalization_boundary, Category.assoc,
        FullNormalization.normalization_higherHomotopy]
      simp only [Category.assoc]

/-- The all-degree normalized Cartan homotopy identity is earned on the actual normalized chains. -/
theorem identity (D : Derivation k A A) (n : ℕ) :
    sum k A D n = normalizedLieDerivative k A D n := by
  apply (cancel_epi (normalization k A n)).1
  rw [normalization_sum, GeneralCartan.normalized_identity_lie]

/-- The actual normalized higher-E/B graded commutator vanishes in every degree of the mixed model. -/
theorem higher_B (D : Derivation k A A) (n : ℕ) :
    (mixed k A).B n ≫ FullNormalization.normalizedHigherHomotopy k A D (n + 1) +
      FullNormalization.normalizedHigherHomotopy k A D n ≫ (mixed k A).B (n + 1) = 0 :=
  FullNormalization.normalized_higher_B k A D n

/-- The descended contraction retains its actual coefficient projection in the normalized mixed model. -/
@[reassoc]
theorem contraction_projection (D : Derivation k A A) (n : ℕ) :
    normalization k A (n + 1) ≫ normalizedContraction k A D n =
      contraction k A D n ≫ normalization k A n :=
  normalization_contraction k A D n

end ModuleCat.Algebra.Hochschild.Cartan.NormalizedCartan

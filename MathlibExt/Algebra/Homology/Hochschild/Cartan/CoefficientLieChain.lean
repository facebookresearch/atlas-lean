/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.Hochschild.Cartan.CoefficientLieFaces

/-!
# Actual coefficient Lie chain and homology maps

The proved coefficient face equations construct an endomorphism
of the original symmetric Hochschild complex. The existing native
normalization map intertwines its degreewise Lie operators, and
its surjectivity earns the normalized chain map. Native homology
functors give the corresponding maps on the actual homology objects.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

variable (k : Type u) [CommRing k] (A : Type v) [CommRing A] [Algebra k A]
  (M : Type w) [AddCommGroup M] [Module k M] [Module A M]
  [SMulCommClass k A M] [IsScalarTower k A M]

local notation "K" => Symmetric.chainComplex k A M
local notation "N" => Symmetric.normalizedChainComplex k A M

/-- The actual degreewise native normalization equation, now exposed for reassociation. -/
@[reassoc]
theorem normalization (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    Coefficients.normalization k A M n ≫ coefficientNormalizedLie k A M D c n =
      coefficientLie k A M D c n ≫ Coefficients.normalization k A M n :=
  coefficientLie_normalization k A M D c n

/-- The native chain-map constructor consumes the earned coefficient Lie/b equations. -/
def chainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) : K ⟶ K :=
  ChainComplex.ofHom (coefficientLie k A M D c) (boundary k A M D c)

@[simp]
theorem chainMap_f (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    (chainMap k A M D c).f n = coefficientLie k A M D c n := rfl

/-- The actual normalized Lie operator commutes with the native normalized boundary. -/
@[reassoc]
theorem normalized_boundary (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    coefficientNormalizedLie k A M D c (n + 1) ≫ N.d (n + 1) n =
      N.d (n + 1) n ≫ coefficientNormalizedLie k A M D c n := by
  apply (cancel_epi (Coefficients.normalization k A M (n + 1))).1
  simp only [Category.assoc]
  rw [normalization_assoc, Coefficients.normalization_boundary,
    Coefficients.normalization_boundary_assoc, normalization]
  simpa only [Category.assoc] using congrArg
    (fun f => f ≫ Coefficients.normalization k A M n) (boundary k A M D c n)

/-- The actual normalized Lie chain map uses the existing normalized complex and its proved boundary equation. -/
def normalizedChainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) : N ⟶ N :=
  ChainComplex.ofHom (coefficientNormalizedLie k A M D c) (normalized_boundary k A M D c)

@[simp]
theorem normalizedChainMap_f (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    (normalizedChainMap k A M D c).f n = coefficientNormalizedLie k A M D c n := rfl

/-- The actual normalization chain map intertwines the earned raw and normalized Lie chain maps. -/
@[reassoc]
theorem normalization_chainMap (D : Derivation k A A) (c : CoefficientConnection k A M D) :
    Symmetric.normalizationProjection k A M ≫ normalizedChainMap k A M D c =
      chainMap k A M D c ≫ Symmetric.normalizationProjection k A M := by
  apply HomologicalComplex.hom_ext
  intro n
  exact normalization k A M D c n

/-- The actual coefficient Lie operation on the original Hochschild homology object. -/
def homologyMap (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    K.homology n ⟶ K.homology n :=
  HomologicalComplex.homologyMap (chainMap k A M D c) n

/-- The corresponding operation on the actual normalized Hochschild homology object. -/
def normalizedHomologyMap (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    N.homology n ⟶ N.homology n :=
  HomologicalComplex.homologyMap (normalizedChainMap k A M D c) n

/-- Native normalization preserves the actual Lie operation on homology. -/
@[reassoc]
theorem normalization_homologyMap (D : Derivation k A A) (c : CoefficientConnection k A M D) (n : ℕ) :
    HomologicalComplex.homologyMap (Symmetric.normalizationProjection k A M) n ≫
        normalizedHomologyMap k A M D c n =
      homologyMap k A M D c n ≫
        HomologicalComplex.homologyMap (Symmetric.normalizationProjection k A M) n := by
  rw [normalizedHomologyMap, homologyMap,
    ← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    normalization_chainMap]

end ModuleCat.Algebra.Hochschild.Cartan.CoefficientLie

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section

namespace WantedExt.Topology.KhovanovGaussianEliminationWanted

open CategoryTheory CategoryTheory.Limits

universe v u

/-- **Gaussian elimination for cochain complexes in an additive category.** Let `𝒜` be an
additive category (preadditive, with finite biproducts) and let `K` be a cochain complex in `𝒜`
indexed by `ℤ`. Fix a degree `n` and decompositions `K.X n ≅ B ⊞ C` and `K.X (n + 1) ≅ D ⊞ E`.
Read through them, suppose that the differential `K.X (n - 1) ⟶ K.X n` has components `α` and
`β`, that the differential `K.X n ⟶ K.X (n + 1)` has the components `φ : B ⟶ D`, `γ : B ⟶ E`,
`δ : C ⟶ D` and `ε : C ⟶ E` (the matrix `(φ δ; γ ε)`), and that the differential
`K.X (n + 1) ⟶ K.X (n + 2)` has components `μ` and `ν`. If `φ` is an isomorphism, then there is
a cochain complex `L` with `L.X n ≅ C`, `L.X (n + 1) ≅ E` and `L.X i ≅ K.X i` in every other
degree `i`, such that, read through these isomorphisms:
* its differentials `L.X (n - 1) ⟶ L.X n ⟶ L.X (n + 1) ⟶ L.X (n + 2)` are `β`, the Schur
  complement `ε - γ φ⁻¹ δ` (written `ε - δ ≫ inv φ ≫ γ` in the diagrammatic order of `≫`) and
  `ν`;
* its other differentials `L.X i ⟶ L.X (i + 1)` are those of `K`;
* `K` is isomorphic to the biproduct of `L` and the two-term complex `φ : B ⟶ D` in degrees
  `n` and `n + 1` (`HomologicalComplex.double`);
* `K` and `L` are homotopy equivalent (`HomotopyEquiv`).

Source: D. Bar-Natan, *Fast Khovanov homology computations*, J. Knot Theory Ramifications 16
(2007), 243–255, Lemma 4.2 (Gaussian elimination, made abstract), p. 5: the segment (3) is
isomorphic to the direct sum segment (4), and both are homotopy equivalent to the segment (5);
read in the author's copy of the edition of May 20, 2007. -/
theorem_wanted cochainComplex_gaussian_elimination {𝒜 : Type u} [Category.{v} 𝒜]
    [Preadditive 𝒜] [HasFiniteBiproducts 𝒜] (K : CochainComplex 𝒜 ℤ) (n : ℤ) {B C D E : 𝒜}
    (eB : K.X n ≅ B ⊞ C) (eD : K.X (n + 1) ≅ D ⊞ E)
    (α : K.X (n - 1) ⟶ B) (β : K.X (n - 1) ⟶ C)
    (hαβ : K.d (n - 1) n ≫ eB.hom = biprod.lift α β)
    (φ : B ⟶ D) (γ : B ⟶ E) (δ : C ⟶ D) (ε : C ⟶ E) [IsIso φ]
    (hd : eB.inv ≫ K.d n (n + 1) ≫ eD.hom = Biprod.ofComponents φ γ δ ε)
    (μ : D ⟶ K.X (n + 2)) (ν : E ⟶ K.X (n + 2))
    (hμν : eD.inv ≫ K.d (n + 1) (n + 2) = biprod.desc μ ν) :
    ∃ (L : CochainComplex 𝒜 ℤ) (eC : L.X n ≅ C) (eE : L.X (n + 1) ≅ E)
      (e : ∀ i, i ≠ n → i ≠ n + 1 → (L.X i ≅ K.X i)),
      L.d (n - 1) n = (e (n - 1) (by omega) (by omega)).hom ≫ β ≫ eC.inv ∧
      L.d n (n + 1) = eC.hom ≫ (ε - δ ≫ inv φ ≫ γ) ≫ eE.inv ∧
      L.d (n + 1) (n + 2) = eE.hom ≫ ν ≫ (e (n + 2) (by omega) (by omega)).inv ∧
      (∀ i (h₀ : i ≠ n) (h₁ : i ≠ n + 1) (h₂ : i + 1 ≠ n) (h₃ : i + 1 ≠ n + 1),
        L.d i (i + 1) = (e i h₀ h₁).hom ≫ K.d i (i + 1) ≫ (e (i + 1) h₂ h₃).inv) ∧
      Nonempty (K ≅ L ⊞ HomologicalComplex.double φ
        (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl)) ∧
      Nonempty (HomotopyEquiv K L)

end WantedExt.Topology.KhovanovGaussianEliminationWanted

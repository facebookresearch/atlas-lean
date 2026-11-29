/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import MathlibExt.Algebra.Homology.Hochschild.ProperShufflePolynomialTotal
public import MathlibExt.Algebra.Category.CommAlgCat.CotangentSimplicial

/-!
# Canonical polynomial proper-shuffle cotangent totals

Let `k` be a commutative rational algebra, `B` a commutative `k`-algebra, and `M` a compatible
`B`-module. In simplicial degree `p`, the polynomial comonad resolution is the free polynomial
algebra on the carrier of `T^p(B)`. Its coefficient Hochschild complex, shifted so degree `n`
is Hochschild degree `n+1`, is quotiented by shuffle products with two positive-degree factors.

The differential-tensor augmentation maps each such column to the single-zero coefficient
cotangent complex. Polynomial presentations prove that these maps are quasi-isomorphisms.
Their naturality gives a map of nonnegative bicomplexes, and the first-quadrant total theorem
gives a quasi-isomorphism on direct-sum totals. The displayed homology isomorphism has the
homology map of this constructed total comparison as its forward map. The algebra and
coefficient carrier universes remain independent.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology
open scoped TensorProduct Simplicial

universe u v w

namespace ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.Canonical

open AugmentedAlgebra

variable (k : Type u) [CommRing k] [Algebra ℚ k] (B : CommAlgCat.{max u v} k)
  (M : Type w) [AddCommGroup M] [Module k M] [Module B M]
  [SMulCommClass k B M] [IsScalarTower k B M]

/-- The augmented polynomial-comonad resolution of `B`.

Its degree `p` is `T^(p+1)(B)`, with faces induced by the comonad counit and its augmentation
to `B`. -/
abbrev resolution := (CommAlgCat.polynomialResolutionOverFunctor.{u, v} k B).obj (Over.mk (𝟙 B))

/-- The simplicial diagram of positive-index proper-shuffle quotient columns.

At polynomial level `p`, column degree `n` is Hochschild degree `n+1` modulo shuffle products
with both factors of positive degree, using the augmentation-induced action on `M`. -/
def diagram : SimplicialObject (ChainComplex (ModuleCat.{max u v w} k) ℕ) :=
  simplicialDiagram k B M (resolution k B)

/-- The coefficient cotangent diagram of the polynomial resolution.

At an augmented polynomial algebra `P → B`, its value is the specified carrier lift of
`M ⊗[P] Ω[P/k]`, with the compatible ground action. -/
def cotangentDiagram : SimplicialObject (ModuleCat.{max u v w} k) :=
  simplicialCotangentDiagram k B M (resolution k B)

/-- The natural proper-shuffle augmentation to single-zero cotangent columns.

The degree-zero word class `m ⊗ p` maps to the lifted differential tensor `m ⊗ dp`. Faces and
degeneracies commute with these column augmentations. -/
def augmentation : diagram k B M ⟶
    cotangentDiagram k B M ⋙ ChainComplex.single₀ (ModuleCat.{max u v w} k) :=
  simplicialAugmentation k B M (resolution k B)

/-- For a commutative ℚ-algebra `k`, a commutative `k`-algebra `B`, and `p : ℕ`,
this is the carrier of the `p`th iterated polynomial-power object of `B`. It is
the generator type presenting degree `p` of the canonical polynomial resolution. -/
abbrev polynomialVariables (p : ℕ) : Type (max u v) := (CommAlgCat.polynomialPower k p).obj B

/-- An alternative name for the generator carrier of polynomial level `p`.

This is the carrier of `T^p(B)`, the variable type for the free algebra `T^(p+1)(B)`. -/
abbrev «variables» (p : ℕ) : Type (max u v) := polynomialVariables k B p

/-- Each polynomial column augmentation is a quasi-isomorphism.

The free polynomial presentation on the carrier of `T^p(B)` supplies the column theorem. -/
theorem augmentation_column_quasiIso (p : ℕ) :
    _root_.QuasiIso ((augmentation k B M).app (op ⦋p⦌)) :=
  simplicialAugmentation_app_quasiIso_of_polynomialPresentation k B M (resolution k B)
    (op ⦋p⦌) (polynomialVariables k B p) (CommAlgCat.polynomialResolutionObjIso k B p)

/-- The nonnegative bicomplex of polynomial proper-shuffle quotient columns.

Its two directions are alternating simplicial faces and the shifted Hochschild differential. -/
def bicomplex : HomologicalComplex₂ (ModuleCat.{max u v w} k) (.down ℕ) (.down ℕ) :=
  simplicialBicomplex k B M (resolution k B)

/-- The nonnegative bicomplex of single-zero coefficient cotangent columns.

Alternating simplicial faces provide its simplicial differential. -/
def cotangentBicomplex : HomologicalComplex₂ (ModuleCat.{max u v w} k) (.down ℕ) (.down ℕ) :=
  simplicialCotangentBicomplex k B M (resolution k B)

/-- The bicomplex map induced by the natural cotangent column augmentation. -/
def bicomplexMap : bicomplex k B M ⟶ cotangentBicomplex k B M :=
  simplicialBicomplexMap k B M (resolution k B)

/-- The outer component in degree `p` is the corresponding polynomial column augmentation. -/
theorem bicomplexMap_f (p : ℕ) :
    (bicomplexMap k B M).f p = (augmentation k B M).app (op ⦋p⦌) := rfl

/-- The finite-antidiagonal direct-sum total of the proper-shuffle bicomplex. -/
abbrev totalComplex : ChainComplex (ModuleCat.{max u v w} k) ℕ := (bicomplex k B M).total (.down ℕ)

/-- The finite-antidiagonal direct-sum total of the coefficient cotangent bicomplex. -/
abbrev cotangentTotalComplex : ChainComplex (ModuleCat.{max u v w} k) ℕ :=
  (cotangentBicomplex k B M).total (.down ℕ)

/-- The signed direct-sum total map induced by the cotangent column augmentation. -/
def totalMap : totalComplex k B M ⟶ cotangentTotalComplex k B M :=
  simplicialTotalMap k B M (resolution k B)

/-- The constructed total cotangent comparison is a quasi-isomorphism.

The polynomial column theorem and first-quadrant total comparison prove this assertion. -/
instance totalMap_quasiIso : _root_.QuasiIso (totalMap k B M) := by
  exact simplicialTotalMap_quasiIso_of_polynomialPresentations k B M (resolution k B)
    («variables» k B) (fun p => CommAlgCat.polynomialResolutionObjIso k B p)

/-- The isomorphism on degree-`n` homology induced by the total cotangent comparison. -/
def totalHomologyIso (n : ℕ) :
    (totalComplex k B M).homology n ≅ (cotangentTotalComplex k B M).homology n :=
  _root_.isoOfQuasiIsoAt (totalMap k B M) n

/-- The forward homology isomorphism is the homology map of the total comparison. -/
theorem totalHomologyIso_hom (n : ℕ) :
    (totalHomologyIso k B M n).hom = HomologicalComplex.homologyMap (totalMap k B M) n := rfl

end ModuleCat.Algebra.Hochschild.Symmetric.RationalProperShuffle.Canonical

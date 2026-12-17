/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalBoundedPrefixes
public import MathlibExt.Algebra.Homology.ProductTotalFinitePrefixResolution
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# The original bounded product-total augmentation

Let $M$ be the original integer bicomplex in $C^{\mathrm{op}}$ and let
$\alpha:M^{\mathrm{flip},0}\to A$ be its original row-zero augmentation.
Assume the recorded homology rows are projective resolutions of $H^q(A)$,
with their actual augmentation maps. First-axis lower support makes a
sufficiently long original prefix capture each homology degree. The
recorded-resolution monomorphism and zero-cokernel equations then force
the same original total augmentation to be a quasi-isomorphism.

No exactness of countable products is used. The complex, augmentation,
recorded rows, total and every prefix projection remain the original ones.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
variable (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))
variable (A : ChainComplex Cᵒᵖ ℤ) (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

local notation "K" => (M.total (.down ℤ)).unop
local notation "X" => productTotalNatFamily M
local notation "χ" => productTotalNatTermIso M hneg
local notation "diag" => productTotalNatDiagonal M
local notation "early" => productTotalNatEarlier M
local notation "rows" => productTotalNatDifferential_rows M hneg
local notation "H" q =>
  ((homologyFunctor Cᵒᵖ (.down ℤ) q).mapHomologicalComplex (.down ℤ)).obj M.flip
local notation "B" q => (ComplexShape.embeddingDownNatToInt.restrictionFunctor Cᵒᵖ).obj (H q)
local notation "u" => (unopFunctor C (.down ℤ)).map
  (rowZeroTotalAugmentationToOriginal M A α w).op

/-- **The original total augmentation is a quasi-isomorphism.** The
actual recorded resolution fields and first-axis lower support suffice;
no exact countable-product assumption or output comparison is supplied.

Source: derived here.
-/
include hneg hbelow in
lemma productTotalRowZeroCoaugmentation_quasiIso_of_bounded_recordedResolutions
    (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
    (hR : ∀ q : ℤ, (R q).complex = B q)
    (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
    (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
    (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q) : QuasiIso u := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let N : ℕ := (n + 1 - bound).toNat
  have hN : n + 1 - bound < ((N + 1 : ℕ) : ℤ) := by
    have ht : n + 1 - bound ≤ ((n + 1 - bound).toNat : ℤ) := Int.self_le_toNat _
    dsimp [N]
    omega
  let p := countableProductPrefixProjection K X χ diag early rows (N + 1)
  let r := countableProductPrefixRestriction K X χ diag early rows
    (N + 1) (N + 2) (Nat.le_succ (N + 1))
  have hrecorded := productTotalNativePrefix_recordedResolution_mono_and_zero
    M hneg A α w R hR π hπ hzero N n
  change Mono (homologyMap (u ≫ p) n) ∧
    homologyMap r n ≫ cokernel.π (homologyMap (u ≫ p) n) = 0 at hrecorded
  letI : Mono (homologyMap (u ≫ p) n) := hrecorded.1
  letI : IsIso (homologyMap r n) :=
    productTotalBoundedPrefixRestriction_homology_isIso M hneg bound hbelow (N + 1) n hN
  have hc : cokernel.π (homologyMap (u ≫ p) n) = 0 := by
    apply (cancel_epi (homologyMap r n)).1
    simpa only [comp_zero] using hrecorded.2
  letI : Epi (homologyMap (u ≫ p) n) :=
    Abelian.epi_of_cokernel_π_eq_zero _ hc
  letI : IsIso (homologyMap (u ≫ p) n) :=
    isIso_of_mono_of_epi _
  letI : IsIso (homologyMap p n) :=
    productTotalBoundedPrefix_homology_isIso M hneg bound hbelow (N + 1) n hN
  have hu : homologyMap u n = homologyMap (u ≫ p) n ≫ inv (homologyMap p n) := by
    rw [homologyMap_comp, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [hu]
  infer_instance

/-- **The same total retains the actual lower term bound.** Every original
term below $b$ vanishes, so the total is a bounded below cochain complex.

Source: derived here.
-/
include hneg hbelow in
lemma productTotalOriginal_isStrictlyGE : K.IsStrictlyGE bound := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  exact productTotalOriginalTerm_isZero_of_lt M hneg bound hbelow n hn

/-- **Injective original cells give injective original total terms.**
Products of the actual injective cells are injective by the categorical
product lifting property; no exactness of products is needed.

Source: derived here.
-/
include hneg in
lemma productTotalOriginalTerm_injective
    (hI : ∀ p q : ℤ, Injective (unop ((M.X p).X q))) (n : ℤ) : Injective (K.X n) := by
  letI : HasProduct (productTotalNatFamily M n) := productTotalNatHasProduct M hneg n
  letI : ∀ r : ℕ, Injective (productTotalNatFamily M n r) := fun r =>
    hI (n - (r : ℤ)) (r : ℤ)
  exact Injective.of_iso (productTotalNatTermIso M hneg n).symm inferInstance

end HomologicalComplex₂

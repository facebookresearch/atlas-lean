/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalFiniteResolutionPrefix
public import MathlibExt.Algebra.Homology.ProductTotalFinitePrefixResolution

/-!
# The original augmentation for unbounded input and finite resolution width

The input chain complex is arbitrary in both integer directions. A fixed finite
resolution-axis width makes the original total equal, through its actual prefix
projection, to every sufficiently wide native prefix. The recorded homology
resolutions earn monomorphism and zero-cokernel equations at such a prefix.
Invertibility of the original bonding map then gives epimorphism, hence the
original augmentation is a quasi-isomorphism. No exact-product or limit argument
is needed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
  (N : ℕ) (htop : ∀ p q : ℤ, (N : ℤ) ≤ q → IsZero ((M.X p).X q))
  (A : ChainComplex Cᵒᵖ ℤ) (α : M.flip.X 0 ⟶ A) (w : M.flip.d 1 0 ≫ α = 0)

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

variable (R : ∀ q : ℤ, ProjectiveResolution (A.homology q))
  (hR : ∀ q : ℤ, (R q).complex = B q)
  (π : ∀ q : ℤ, B q ⟶ (ChainComplex.single₀ Cᵒᵖ).obj (A.homology q))
  (hπ : ∀ q : ℤ, hR q ▸ (R q).π = π q)
  (hzero : ∀ q : ℤ, (π q).f 0 = homologyMap α q)

/-- **The actual original augmentation is a quasi-isomorphism.** The original
recorded homology-resolution data and finite resolution support suffice for any
integer-unbounded original input $A$. The prefix at width $N+1$ and its actual
bonding map are already invertible, so the native recorded-prefix equations
force the original augmentation's homology map to be invertible in every degree.

Source: derived here. -/
lemma productTotalRowZeroCoaugmentation_quasiIso_of_finite_resolution_width : QuasiIso u := by
  letI : ∀ i : ℤ, HasProduct (productTotalNatFamily M i) :=
    fun i => productTotalNatHasProduct M hneg i
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let pr := countableProductPrefixProjection K X χ diag early rows (N + 1)
  let ρ := countableProductPrefixRestriction K X χ diag early rows
    (N + 1) (N + 2) (Nat.le_succ (N + 1))
  let a := homologyMap (u ≫ pr) n
  let d := homologyMap ρ n
  obtain ⟨ha, hz⟩ := productTotalNativePrefix_recordedResolution_mono_and_zero
    M hneg A α w R hR π hπ hzero N n
  letI : Mono a := ha
  letI : IsIso pr := productTotalFiniteResolutionPrefix_isIso M hneg N htop (N + 1) (by omega)
  letI : IsIso ρ := productTotalFiniteResolutionRestriction_isIso
    M hneg N htop (N + 1) (N + 2) (by omega) (Nat.le_succ (N + 1))
  letI : IsIso d := inferInstance
  have hπ : cokernel.π a = 0 := by
    apply (cancel_epi d).1
    simpa only [zero_comp] using hz
  haveI : Epi a := (epi_iff_cokernel_π_eq_zero a).2 hπ
  haveI : IsIso a := isIso_of_mono_of_epi a
  have hmap : homologyMap u n = a ≫ (asIso (homologyMap pr n)).inv := by
    apply (cancel_mono (homologyMap pr n)).1
    dsimp [a]
    simp only [homologyMap_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hmap]
  infer_instance

end HomologicalComplex₂

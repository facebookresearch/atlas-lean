/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalHomologyFiltration
public import MathlibExt.Algebra.Homology.ProductTotalTailModelSpectralSequence
public import MathlibExt.Algebra.Homology.ResolutionProductTailFirstPage
public import MathlibExt.Algebra.Homology.SpectralSequence.FiniteFirstInterval

/-!
# Actual tails of a product total supported in one resolution column

The empty prefix has zero target, so its actual kernel inclusion identifies
the zeroth tail with the original total. Every positive prefix detects the
only possibly nonzero coordinate; its kernel is therefore zero. These facts
use the native total's earned product fan and the original prefix maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace HomologicalComplex₂

variable {C : Type u} [Category.{v} C] [Abelian C]
  (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ)) [M.HasTotal (.down ℤ)]
  (hColumn : ∀ i r : ℤ, r ≠ 0 → IsZero ((M.X i).X r))

local notation "hneg" => fun i r hr => hColumn i r (ne_of_lt hr)
local notation "K" => M.dualResolutionTotal
local notation "X" => productTotalNatFamily M

local instance singleColumnFamily_hasProduct (n : ℤ) : HasProduct (X n) :=
  productTotalNatHasProduct M hneg n

/-- The actual empty finite prefix is a zero cochain complex. -/
theorem singleColumnPrefixZero_isZero : IsZero (productTotalPrefixComplex M hneg 0) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply HomologicalComplex.hom_ext
  intro n
  change (𝟙 (∏ᶜ (fun r : Fin 0 => X n r.val))) = 0
  apply Pi.hom_ext
  intro r
  exact Fin.elim0 r

/-- The original map to the empty prefix is the zero morphism. -/
@[simp]
theorem singleColumnPrefixZero_projection : productTotalPrefixProjection M hneg 0 = 0 :=
  (singleColumnPrefixZero_isZero M hColumn).eq_of_tgt _ _

/-- The actual zeroth kernel-tail inclusion is invertible. -/
instance singleColumnTailZero_inclusion_isIso :
    IsIso (kernel.ι (productTotalPrefixProjection M hneg 0)) := by
  rw [singleColumnPrefixZero_projection M hColumn]
  infer_instance

/-- The zeroth actual kernel tail identifies with the same original total. -/
def singleColumnTailZeroIso :
    (productTotalNativeTailFunctor M hneg).obj (0 : OrderDual ℤ) ≅ K :=
  asIso (kernel.ι (productTotalPrefixProjection M hneg 0))

/-- The zeroth-tail comparison is its original native inclusion. -/
@[simp]
theorem singleColumnTailZeroIso_hom :
    (singleColumnTailZeroIso M hColumn).hom =
      kernel.ι (productTotalPrefixProjection M hneg 0) := rfl

/-- Every positive actual prefix detects all possibly nonzero total coordinates. -/
theorem singleColumnPrefixProjection_mono (N : ℕ) (hN : 0 < N) :
    Mono (productTotalPrefixProjection M hneg N) := by
  constructor
  intro Z f g hfg
  apply HomologicalComplex.hom_ext
  intro n
  apply (productTotalNatFanIsLimit M hneg n).hom_ext
  rintro ⟨r⟩
  change f.f n ≫ productTotalNatProjection M n r =
    g.f n ≫ productTotalNatProjection M n r
  by_cases hr : r < N
  · have hn := congrArg (fun t => t.f n) hfg
    have hπ := congrArg (fun t => t ≫ Pi.π (fun k : Fin N => X n k.val) ⟨r, hr⟩) hn
    simpa only [HomologicalComplex.comp_f, productTotalPrefixProjection,
      HomologicalComplex.countableProductPrefixProjection_f, Category.assoc, Category.comp_id,
      Pi.finitePrefixProjection, Pi.map'_comp_π,
      productTotalNatTermIso_hom_π] using hπ
  · have hz : IsZero (X n r) :=
      (hColumn (n - (r : ℤ)) (r : ℤ) (by omega)).unop
    exact hz.eq_of_tgt _ _

/-- Every positive actual kernel tail is zero. -/
theorem singleColumnTailPos_isZero (p : ℤ) (hp : 0 < p) :
    IsZero ((productTotalNativeTailFunctor M hneg).obj (p : OrderDual ℤ)) := by
  haveI : Mono (productTotalPrefixProjection M hneg p.toNat) :=
    singleColumnPrefixProjection_mono M hColumn p.toNat (by omega)
  have hι : kernel.ι (productTotalPrefixProjection M hneg p.toNat) = 0 := by
    apply (cancel_mono (productTotalPrefixProjection M hneg p.toNat)).1
    simp only [kernel.condition, zero_comp]
  change IsZero (kernel (productTotalPrefixProjection M hneg p.toNat))
  apply (IsZero.iff_id_eq_zero _).mpr
  apply (cancel_mono (kernel.ι (productTotalPrefixProjection M hneg p.toNat))).1
  simp only [Category.id_comp, zero_comp, hι]

/-- The computed original-tail model retains the original total at cutoff zero. -/
def singleColumnOriginalTailZeroIso : M.dualResolutionTail 0 ≅ K :=
  productTotalTailModelIso M hneg 0 ≪≫ singleColumnTailZeroIso M hColumn

/-- Its morphism is the actual original tail-to-total inclusion. -/
@[simp]
theorem singleColumnOriginalTailZeroIso_hom :
    (singleColumnOriginalTailZeroIso M hColumn).hom = M.dualResolutionTailInclusion 0 := by
  rw [singleColumnOriginalTailZeroIso, Iso.trans_hom, singleColumnTailZeroIso_hom,
    productTotalTailModelIso_hom_ι]

/-- Every positive original physical tail is zero through the computed ambient model. -/
theorem singleColumnOriginalTailPos_isZero (p : ℤ) (hp : 0 < p) :
    IsZero (M.dualResolutionTail p) :=
  (singleColumnTailPos_isZero M hColumn p hp).of_iso (productTotalTailModelIso M hneg p)

/-- The actual zeroth-to-next-tail morphism is zero, with its original native endpoints. -/
theorem singleColumnTailOneMap_zero :
    (productTotalNativeIncreasingTailFunctor M hneg).map
      (homOfLE (show (-1 : ℤ) ≤ 0 by omega)) = 0 :=
  (singleColumnTailPos_isZero M hColumn 1 (by omega)).eq_of_src _ _

/-- Native E₁ support is earned from the original single-column bicomplex. -/
theorem singleColumnKernelFirstInterval :
    (productTotalKernelSpectralSequence M hneg).FirstIntervalSupported 1 0 0 le_rfl := by
  intro p q hp
  have hp0 : p ≠ 0 := by omega
  have hOld := M.dualResolutionTailSpectralSequenceE1_isZero p
    (fun i => hColumn i p hp0) q
  let e := (SpectralSequence.pageFunctor C
    (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 1 le_rfl).mapIso
      (productTotalSpectralSequenceModelIso M hneg).symm
  exact hOld.of_iso ((HomologicalComplex.eval C
    (ComplexShape.up' ((1, 0) : ℤ × ℤ)) (p, q)).mapIso e)

/-- Every actual native page differential vanishes by the earned one-column support. -/
theorem singleColumnKernel_page_d_zero (r : ℤ) (hr : 1 ≤ r) (i j : ℤ × ℤ) :
    ((productTotalKernelSpectralSequence M hneg).page r hr).d i j = 0 :=
  (productTotalKernelSpectralSequence M hneg).firstInterval_d_eq_zero 0 0
    (singleColumnKernelFirstInterval M hColumn) r hr (by omega) i j

end HomologicalComplex₂

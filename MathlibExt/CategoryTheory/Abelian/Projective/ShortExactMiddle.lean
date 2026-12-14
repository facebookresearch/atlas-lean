/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# A supplied short exact chain row gives the middle projective resolution

Let C be abelian, and let A₁ → A₂ → A₃ be short exact. Given projective resolutions of the two
endpoints, a degreewise short exact chain row P₁ → K₂ → P₃ and an augmentation of that row to the
original single-complex row, the supplied K₂ and its supplied augmentation form a projective
resolution of A₂. Projectivity follows from the actual split degree rows. The native homology
sequence proves positive exactness, while the short five lemma proves the actual augmentation
isomorphism in degree zero. No middle projectivity or augmentation isomorphism is assumed.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CategoryTheory.ProjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- A short exact row with projective endpoints has projective middle object: the actual
projective quotient splits the row, and the middle is the endpoint biproduct. -/
theorem projective_middle_of_shortExact (S : ShortComplex C) (hS : S.ShortExact)
    [Projective S.X₁] [Projective S.X₃] : Projective S.X₂ :=
  Projective.of_iso (hS.splittingOfProjective.isoBinaryBiproduct).symm inferInstance

/-- In a short exact nonnegative chain row with zero H₁ in the right endpoint, the original
degree-zero homology row is short exact. Its left Mono follows from the native connecting
window, and its right Epi from the absence of an outgoing differential at zero. -/
theorem homologyZeroRow_shortExact (S : ShortComplex (ChainComplex C ℕ)) (hS : S.ShortExact)
    (h₃ : S.X₃.ExactAt 1) :
    (S.map (homologyFunctor C (ComplexShape.down ℕ) 0)).ShortExact where
  exact := hS.homology_exact₂ 0
  mono_f := by
    have hzero : hS.δ 1 0 (ComplexShape.down_mk 1 0 rfl) = 0 :=
      h₃.isZero_homology.eq_zero_of_src _
    exact (ShortComplex.exact_iff_mono _ hzero).1
      (hS.homology_exact₁ 1 0 (ComplexShape.down_mk 1 0 rfl))
  epi_g := by
    haveI : Epi S.g := hS.epi_g
    exact epi_homologyMap_of_epi_of_not_rel S.g 0 (fun j hj =>
      Nat.noConfusion (show Nat.succ j = 0 from hj))

/-- Native single-complex homology identifies the original augmentation row with A itself. -/
def singleHomologyZeroRowIso (A : ShortComplex C) :
    ((A.map (ChainComplex.single₀ C)).map
      (homologyFunctor C (ComplexShape.down ℕ) 0)) ≅ A :=
  let e := homologyFunctorSingleIso C (ComplexShape.down ℕ) 0
  ShortComplex.isoMk (e.app A.X₁) (e.app A.X₂) (e.app A.X₃)
    (e.hom.naturality A.f).symm (e.hom.naturality A.g).symm

section Middle

variable (A : ShortComplex C) (hA : A.ShortExact)
  (P₁ : ProjectiveResolution A.X₁) (P₃ : ProjectiveResolution A.X₃)
  (K₂ : ChainComplex C ℕ) (f : P₁.complex ⟶ K₂) (g : K₂ ⟶ P₃.complex)
  (hfg : f ≫ g = 0)
  (hRows : ∀ n : ℕ, ((ShortComplex.mk f g hfg).map (eval C (ComplexShape.down ℕ) n)).ShortExact)
  (π₂ : K₂ ⟶ (ChainComplex.single₀ C).obj A.X₂)
  (hleft : P₁.π ≫ (ChainComplex.single₀ C).map A.f = f ≫ π₂)
  (hright : π₂ ≫ (ChainComplex.single₀ C).map A.g = g ≫ P₃.π)

include hRows in
/-- The supplied degreewise short exact row is short exact as a row of native chain complexes.
-/
theorem suppliedChainRow_shortExact : (ShortComplex.mk f g hfg).ShortExact :=
  shortExact_of_degreewise_shortExact _ hRows

include hRows in
/-- Each supplied middle term is projective by its actual split degreewise row. -/
theorem suppliedMiddle_projective (n : ℕ) : Projective (K₂.X n) :=
  projective_middle_of_shortExact _ (hRows n)

include hRows in
/-- The supplied middle chain complex is exact in every positive degree, by the native homology
sequence and the two original endpoint resolutions. -/
theorem suppliedMiddle_exactAt_succ (n : ℕ) : K₂.ExactAt (n + 1) :=
  (suppliedChainRow_shortExact A P₁ P₃ K₂ f g hfg hRows).exactAt_X₂ (n + 1)
    (P₁.complex_exactAt_succ n) (P₃.complex_exactAt_succ n)

/-- The supplied augmentation and its two actual commutations form a native short-complex map.
-/
def suppliedAugmentationHom : ShortComplex.mk f g hfg ⟶ A.map (ChainComplex.single₀ C) where
  τ₁ := P₁.π
  τ₂ := π₂
  τ₃ := P₃.π
  comm₁₂ := hleft
  comm₂₃ := hright

/-- The actual map on degree-zero homology is followed only by the native original single-row
normalization; its middle component is the supplied augmentation's H₀ map. -/
def suppliedAugmentationHomologyZero :
    (ShortComplex.mk f g hfg).map (homologyFunctor C (ComplexShape.down ℕ) 0) ⟶ A :=
  (homologyFunctor C (ComplexShape.down ℕ) 0).mapShortComplex.map
      (suppliedAugmentationHom A P₁ P₃ K₂ f g hfg π₂ hleft hright) ≫
    (singleHomologyZeroRowIso A).hom

include hA hRows hleft hright in
/-- The short five lemma earns the actual middle augmentation's degree-zero homology isomorphism
from the two endpoint resolution maps and the original short exact augmentation row. -/
theorem suppliedAugmentation_isIso_homologyZero : IsIso (homologyMap π₂ 0) := by
  let φ := suppliedAugmentationHomologyZero A P₁ P₃ K₂ f g hfg π₂ hleft hright
  haveI : IsIso (homologyMap P₁.π 0) :=
    (quasiIsoAt_iff_isIso_homologyMap P₁.π 0).1 inferInstance
  haveI : IsIso (homologyMap P₃.π 0) :=
    (quasiIsoAt_iff_isIso_homologyMap P₃.π 0).1 inferInstance
  haveI : IsIso φ.τ₁ := by
    change IsIso (homologyMap P₁.π 0 ≫
      ((homologyFunctorSingleIso C (ComplexShape.down ℕ) 0).app A.X₁).hom)
    infer_instance
  haveI : IsIso φ.τ₃ := by
    change IsIso (homologyMap P₃.π 0 ≫
      ((homologyFunctorSingleIso C (ComplexShape.down ℕ) 0).app A.X₃).hom)
    infer_instance
  haveI : IsIso φ.τ₂ := ShortComplex.isIso₂_of_shortExact_of_isIso₁₃ φ
    (homologyZeroRow_shortExact _ (suppliedChainRow_shortExact A P₁ P₃ K₂ f g hfg hRows)
      (P₃.complex_exactAt_succ 0)) hA
  have h : IsIso (homologyMap π₂ 0 ≫
      ((homologyFunctorSingleIso C (ComplexShape.down ℕ) 0).app A.X₂).hom) := by
    change IsIso φ.τ₂
    infer_instance
  exact (isIso_comp_right_iff (homologyMap π₂ 0)
    ((homologyFunctorSingleIso C (ComplexShape.down ℕ) 0).app A.X₂).hom).1 h

include hA hRows hleft hright in
/-- The actual supplied augmentation is a quasi-isomorphism: degree zero uses the short five
lemma and every positive degree uses the native exact homology sequence. -/
theorem suppliedAugmentation_quasiIso : QuasiIso π₂ := by
  constructor
  intro n
  cases n with
  | zero =>
    exact (quasiIsoAt_iff_isIso_homologyMap π₂ 0).2
      (suppliedAugmentation_isIso_homologyZero A hA P₁ P₃ K₂ f g hfg hRows π₂ hleft hright)
  | succ n =>
    exact (quasiIsoAt_iff_exactAt π₂ (n + 1)
      (suppliedMiddle_exactAt_succ A P₁ P₃ K₂ f g hfg hRows n)).2
        (ChainComplex.exactAt_succ_single_obj A.X₂ n)

/-- A degreewise short exact chain row with the two specified endpoint projective resolutions and
a compatible original augmentation row gives the supplied middle projective resolution. -/
def ofDegreewiseShortExact : ProjectiveResolution A.X₂ where
  complex := K₂
  projective n := suppliedMiddle_projective A P₁ P₃ K₂ f g hfg hRows n
  π := π₂
  quasiIso := suppliedAugmentation_quasiIso A hA P₁ P₃ K₂ f g hfg hRows π₂ hleft hright

end Middle

end CategoryTheory.ProjectiveResolution

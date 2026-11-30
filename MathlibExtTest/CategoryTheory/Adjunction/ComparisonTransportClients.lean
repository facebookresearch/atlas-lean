/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

import MathlibExt.CategoryTheory.NatIso.ComparisonCoherence
import MathlibExt.CategoryTheory.Adjunction.ComparisonMonadIso
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Equiv.Basic
meta import Mathlib.Tactic.NormNum
meta import Mathlib.Tactic.Ring

/-!
# Nonidentity comparisons of rational module functors

Scalar natural transformations on rational modules give nonidentity functor comparisons.
The identity-normalization example uses scalars one half and two. The composition example
transports the successive scalars seven and eleven through comparison scalars two, three,
and five, obtaining the nonzero composite scalar 385/2.

The identity functor also has adjunctions with unit scalar two or three and inverse counit.
Their induced monads are compared by scalar three halves. Transport by scalar five changes
the unit at one from two to ten; every triangle and compatibility equation is earned from
the rational module action.
-/

open CategoryTheory

noncomputable section

namespace MathlibExtTest.ComparisonTransport

abbrev C := ModuleCat.{0} ℚ
abbrev I : C ⥤ C := 𝟭 C
abbrev Q : C := ModuleCat.of ℚ ℚ

def scale (r : ℚ) : I ⟶ I where
  app M := ModuleCat.ofHom (r • LinearMap.id)
  naturality {M N} f := by
    ext x
    change r • f.hom x = f.hom (r • x)
    exact (f.hom.map_smul r x).symm

def scaleIso (r : ℚ) (hr : r ≠ 0) : I ≅ I :=
  NatIso.ofComponents
    (fun M => (LinearEquiv.smulOfNeZero ℚ M r hr).toModuleIso)
    (fun {M N} f => by
      ext x
      change r • f.hom x = f.hom (r • x)
      exact (f.hom.map_smul r x).symm)

def intoComposite (r : ℚ) : I ⟶ I ⋙ I :=
  scale r ≫ (Functor.leftUnitor I).inv

lemma scale_comp (r s : ℚ) : scale r ≫ scale s = scale (s * r) := by
  ext M x
  change s • (r • x) = (s * r) • x
  exact smul_smul s r x

/-- A nonidentity coordinate comparison transfers normalization to the identity. -/
example : intoComposite (1 / 2) ≫ Functor.whiskerRight (scaleIso 2 (by norm_num)).hom I =
    𝟙 I := by
  apply NatIso.whiskered_identity_of_commSq
    (scaleIso 3 (by norm_num)) I (scaleIso 2 (by norm_num))
    (intoComposite (1 / 2)) (intoComposite (1 / 2))
  · ext M x
    change (3 : ℚ) • ((1 / 2 : ℚ) • x) = (1 / 2 : ℚ) • ((3 : ℚ) • x)
    simp only [smul_smul]
    norm_num
  · ext M x
    change (2 : ℚ) • ((1 / 2 : ℚ) • x) = x
    simp only [smul_smul]
    norm_num

/-- Three distinct comparisons transport a genuinely nonzero composite. -/
example : intoComposite (21 / 2) ≫ Functor.whiskerLeft I (intoComposite (55 / 3)) ≫
    (Functor.associator I I I).inv ≫
      Functor.whiskerRight (Functor.leftUnitor I).hom I = intoComposite (385 / 2) := by
  apply NatIso.whiskered_composition_of_commSq
    (scaleIso 2 (by norm_num)) (scaleIso 3 (by norm_num)) (scaleIso 5 (by norm_num))
    I I I (Functor.leftUnitor I)
    (intoComposite 7) (intoComposite (21 / 2))
    (intoComposite 11) (intoComposite (55 / 3))
    (intoComposite 77) (intoComposite (385 / 2))
  · ext M x
    change (3 : ℚ) • ((7 : ℚ) • x) = (21 / 2 : ℚ) • ((2 : ℚ) • x)
    simp only [smul_smul]
    norm_num
  · ext M x
    change (5 : ℚ) • ((11 : ℚ) • x) = (55 / 3 : ℚ) • ((3 : ℚ) • x)
    simp only [smul_smul]
    norm_num
  · ext M x
    change (5 : ℚ) • ((77 : ℚ) • x) = (385 / 2 : ℚ) • ((2 : ℚ) • x)
    simp only [smul_smul]
    norm_num
  · ext M x
    change (11 : ℚ) • ((7 : ℚ) • x) = (77 : ℚ) • x
    simp only [smul_smul]
    norm_num

example : ((intoComposite (385 / 2)).app Q).hom (1 : ℚ) = (385 / 2 : ℚ) := by
  change (385 / 2 : ℚ) * 1 = _
  norm_num

example : ((intoComposite (385 / 2)).app Q).hom (1 : ℚ) ≠ 0 := by
  change (385 / 2 : ℚ) * 1 ≠ 0
  norm_num

/-- Different endpoint normalizations give the same nonzero conjugated coordinate. -/
example :
    (((scaleIso 2 (by norm_num)).app Q).hom ≫ (scale 7).app Q ≫
      ((scaleIso 3 (by norm_num)).app Q).inv) ≫ ((scaleIso 6 (by norm_num)).app Q).hom =
    ((scaleIso 4 (by norm_num)).app Q).hom ≫ (scale 7).app Q := by
  apply Iso.normalized_conjugate_square
    ((scaleIso 2 (by norm_num)).app Q) ((scaleIso 3 (by norm_num)).app Q)
    ((scaleIso 4 (by norm_num)).app Q) ((scaleIso 6 (by norm_num)).app Q)
    ((scaleIso 3 (by norm_num)).app Q) ((scaleIso 3 (by norm_num)).app Q)
    ((scaleIso 6 (by norm_num)).app Q) ((scaleIso 6 (by norm_num)).app Q)
    ((scale 7).app Q) ((scale 7).app Q) ((scale 7).app Q)
  all_goals
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (_ : ℚ) • ((_ : ℚ) • x) = (_ : ℚ) • ((_ : ℚ) • x)
    simp only [smul_smul]
    norm_num

abbrev scaledAdjunction (r : ℚ) (hr : r ≠ 0) : I ⊣ I where
  unit := intoComposite r
  counit := (Functor.leftUnitor I).hom ≫ scale r⁻¹
  left_triangle_components M := by
    ext x
    change r⁻¹ • (r • x) = x
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
  right_triangle_components M := by
    ext x
    change r⁻¹ • (r • x) = x
    rw [smul_smul, inv_mul_cancel₀ hr, one_smul]

def comparison : (scaledAdjunction 2 (by norm_num)).toMonad ≅
    (scaledAdjunction 3 (by norm_num)).toMonad :=
  Adjunction.comparisonMonadIso
    (scaledAdjunction 2 (by norm_num)) (scaledAdjunction 3 (by norm_num))
    (Iso.refl I) (scaleIso (3 / 2) (by norm_num))
    (fun M => by
      ext x
      change (3 / 2 : ℚ) • ((2 : ℚ) • x) = (3 : ℚ) • x
      simp only [smul_smul]
      norm_num)
    (fun M => by
      ext x
      change (3 : ℚ)⁻¹ • ((3 / 2 : ℚ) • x) = (2 : ℚ)⁻¹ • x
      simp only [smul_smul]
      norm_num)

example : (comparison.hom.app Q).hom (1 : ℚ) = (3 / 2 : ℚ) := by
  have h := ConcreteCategory.congr_hom (comparison.hom.app_η Q) (1 : ℚ)
  change (comparison.hom.app Q).hom ((2 : ℚ) * 1) = (3 : ℚ) * 1 at h
  have hs := (comparison.hom.app Q).hom.map_smul (2 : ℚ) (1 : ℚ)
  change (comparison.hom.app Q).hom ((2 : ℚ) * 1) =
    (2 : ℚ) * (comparison.hom.app Q).hom (1 : ℚ) at hs
  have hv : (2 : ℚ) * (comparison.hom.app Q).hom (1 : ℚ) = 3 := by
    simpa only [mul_one] using hs.symm.trans h
  apply (mul_left_cancel₀ (show (2 : ℚ) ≠ 0 by norm_num))
  exact hv.trans (by norm_num)

example : (comparison.hom.app Q).hom (1 : ℚ) ≠ (1 : ℚ) := by
  intro he
  have h := ConcreteCategory.congr_hom (comparison.hom.app_η Q) (1 : ℚ)
  change (comparison.hom.app Q).hom ((2 : ℚ) * 1) = (3 : ℚ) * 1 at h
  have hs := (comparison.hom.app Q).hom.map_smul (2 : ℚ) (1 : ℚ)
  change (comparison.hom.app Q).hom ((2 : ℚ) * 1) =
    (2 : ℚ) * (comparison.hom.app Q).hom (1 : ℚ) at hs
  have hv := hs.symm.trans h
  norm_num [he] at hv

example :
    ((Adjunction.rightAdjointMonadIso (scaledAdjunction 2 (by norm_num))
      (scaledAdjunction 3 (by norm_num))).hom.app Q).hom (1 : ℚ) = (3 / 2 : ℚ) := by
  let a : I ⊣ I := scaledAdjunction 2 (by norm_num)
  let b : I ⊣ I := scaledAdjunction 3 (by norm_num)
  let e : a.toMonad ≅ b.toMonad := Adjunction.rightAdjointMonadIso a b
  let f : Q ⟶ Q := (Adjunction.rightAdjointUniq a b).hom.app Q
  have he : e.hom.app Q = f := Adjunction.rightAdjointMonadIso_hom_app a b Q
  have hun : a.unit.app Q ≫ f = b.unit.app Q :=
    Adjunction.unit_rightAdjointUniq_hom_app a b Q
  have h := ConcreteCategory.congr_hom hun (1 : ℚ)
  change f.hom ((2 : ℚ) * 1) = (3 : ℚ) * 1 at h
  have h' : (2 : ℚ) * f.hom (1 : ℚ) = 3 := by
    have hs := f.hom.map_smul (2 : ℚ) (1 : ℚ)
    change f.hom ((2 : ℚ) * 1) = (2 : ℚ) * f.hom (1 : ℚ) at hs
    simpa only [mul_one] using hs.symm.trans h
  have hf : f.hom (1 : ℚ) = (3 / 2 : ℚ) := by
    apply (mul_left_cancel₀ (show (2 : ℚ) ≠ 0 by norm_num))
    exact h'.trans (by norm_num)
  have hp := congrArg (fun g : Q ⟶ Q => g.hom (1 : ℚ)) he
  exact hp.trans hf

abbrev transported := (scaledAdjunction 2 (by norm_num)).toMonad.transport
  (scaleIso 5 (by norm_num))

example : (transported.η.app Q).hom (1 : ℚ) = (10 : ℚ) := by
  change (5 : ℚ) * ((2 : ℚ) * 1) = _
  norm_num

example : ((Adjunction.monadTransportIso (scaledAdjunction 2 (by norm_num)).toMonad
    (scaleIso 5 (by norm_num))).hom.app Q).hom (1 : ℚ) = (5 : ℚ) := by
  let T : Monad C := (scaledAdjunction 2 (by norm_num)).toMonad
  let i : T.toFunctor ≅ I := scaleIso 5 (by norm_num)
  let e : T ≅ T.transport i := Adjunction.monadTransportIso T i
  have he : e.hom.app Q = i.hom.app Q := Adjunction.monadTransportIso_hom_app T i Q
  have hp := congrArg (fun g : Q ⟶ Q => g.hom (1 : ℚ)) he
  have hi : (i.hom.app Q).hom (1 : ℚ) = (5 : ℚ) := by
    change (5 : ℚ) * 1 = 5
    norm_num
  exact hp.trans hi

end MathlibExtTest.ComparisonTransport

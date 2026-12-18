/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.SequenceNaturalSplittingSourcePullback

/-!
# Actual coherent splitting maps under original coefficient isomorphisms

An actual natural isomorphism e:L≅L' transports original coherent retraction
and section maps through e.inv/e.hom. Native Splitting.ofIso earns the three
objectwise splitting equations, while actual e naturality and original σ source
naturality earn coherent source equations. No expected coefficient splitting or
boundary conclusion is assumed. The underlying maps retain their diagrammatic
order and independent original source/category worlds.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex.SequenceNaturalSplitting

universe uC vC uR v

variable {C : Type uC} [Category.{vC} C] {R : Type uR} [Ring R]
  {L L' : C ⥤ ShortComplex (ModuleCat.{v} R)}
  (σ : SequenceNaturalSplitting L) (e : L ≅ L')

/-- **Original coefficient isomorphisms transport coherent actual splitting maps.**
For e:L≅L', the target retraction is e.inv₂;σ.r;e.hom₁ and the target
section is e.inv₃;σ.s;e.hom₂. Native original Splitting.ofIso gives their
objectwise equations. Original σ source naturality and actual e naturality
give the two coherent source squares, with no expected splitting field.

Source: derived here.
-/
def mapCoefficientIso : SequenceNaturalSplitting L' where
  r X := (e.inv.app X).τ₂ ≫ σ.r X ≫ (e.hom.app X).τ₁
  s X := (e.inv.app X).τ₃ ≫ σ.s X ≫ (e.hom.app X).τ₂
  f_r X := ((σ.splitting X).ofIso (e.app X)).f_r
  s_g X := ((σ.splitting X).ofIso (e.app X)).s_g
  id X := ((σ.splitting X).ofIso (e.app X)).id
  r_naturality X Y u := by
    have hi := congrArg (fun f => f.τ₂) (e.inv.naturality u)
    have hh := congrArg (fun f => f.τ₁) (e.hom.naturality u)
    calc
      (L'.map u).τ₂ ≫ (e.inv.app Y).τ₂ ≫ σ.r Y ≫ (e.hom.app Y).τ₁ =
          (e.inv.app X).τ₂ ≫ (L.map u).τ₂ ≫ σ.r Y ≫ (e.hom.app Y).τ₁ := by
            simpa only [Category.assoc] using congrArg
              (fun f => f ≫ σ.r Y ≫ (e.hom.app Y).τ₁) hi
      _ = (e.inv.app X).τ₂ ≫ σ.r X ≫ (L.map u).τ₁ ≫ (e.hom.app Y).τ₁ := by
            simpa only [Category.assoc] using congrArg
              (fun f => (e.inv.app X).τ₂ ≫ f ≫ (e.hom.app Y).τ₁)
              (σ.r_naturality u)
      _ = (e.inv.app X).τ₂ ≫ σ.r X ≫ (e.hom.app X).τ₁ ≫ (L'.map u).τ₁ := by
            simpa only [Category.assoc] using congrArg
              (fun f => (e.inv.app X).τ₂ ≫ σ.r X ≫ f) hh
  s_naturality X Y u := by
    have hi := congrArg (fun f => f.τ₃) (e.inv.naturality u)
    have hh := congrArg (fun f => f.τ₂) (e.hom.naturality u)
    calc
      (L'.map u).τ₃ ≫ (e.inv.app Y).τ₃ ≫ σ.s Y ≫ (e.hom.app Y).τ₂ =
          (e.inv.app X).τ₃ ≫ (L.map u).τ₃ ≫ σ.s Y ≫ (e.hom.app Y).τ₂ := by
            simpa only [Category.assoc] using congrArg
              (fun f => f ≫ σ.s Y ≫ (e.hom.app Y).τ₂) hi
      _ = (e.inv.app X).τ₃ ≫ σ.s X ≫ (L.map u).τ₂ ≫ (e.hom.app Y).τ₂ := by
            simpa only [Category.assoc] using congrArg
              (fun f => (e.inv.app X).τ₃ ≫ f ≫ (e.hom.app Y).τ₂)
              (σ.s_naturality u)
      _ = (e.inv.app X).τ₃ ≫ σ.s X ≫ (e.hom.app X).τ₂ ≫ (L'.map u).τ₂ := by
            simpa only [Category.assoc] using congrArg
              (fun f => (e.inv.app X).τ₃ ≫ σ.s X ≫ f) hh

/-- **The transported coherent maps recover the native original coefficient splitting.**
For X, the native splitting associated with mapCoefficientIso uses exactly
the retraction and section from (σ.splitting X).ofIso(e.app X). Its objectwise
normalization is therefore the original native coefficient transport, with no
second splitting factory or expected equation assumed.

Source: derived here.
-/
theorem mapCoefficientIso_splitting (X : C) :
    (σ.mapCoefficientIso e).splitting X = (σ.splitting X).ofIso (e.app X) := rfl

end CategoryTheory.ShortComplex.SequenceNaturalSplitting

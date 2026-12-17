/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Actual projective image and cokernel objects give a generalized inverse

For $f:X\to Y$ in an abelian category, projectivity of the actual cokernel
splits $\operatorname{im}f\to Y\to\operatorname{coker}f$. Projectivity of the
actual image supplies a section of $X\to\operatorname{im}f$. Their composite
is an original map $g_f:Y\to X$ satisfying $fg_ff=f$ and $g_ffg_f=g_f$.

Source: derived here.
-/

@[expose] public section

universe u v

namespace CategoryTheory.Abelian

open CategoryTheory.Limits

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (f : X ⟶ Y)

/-- **The actual image-cokernel sequence splits for a projective cokernel.**
For projective $\operatorname{coker}f$, the original sequence
$\operatorname{im}f\to Y\to\operatorname{coker}f$ has a native splitting.

Source: derived here. -/
def imageCokernelSplittingOfProjectiveCokernel [Projective (cokernel f)] :
    (ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
      (kernel.condition (cokernel.π f))).Splitting := by
  let S := ShortComplex.mk (Abelian.image.ι f) (cokernel.π f)
    (kernel.condition (cokernel.π f))
  have hS : S.ShortExact :=
    { exact := S.exact_of_g_is_cokernel
        (isCokernelOfComp (Abelian.factorThruImage f) f (cokernelIsCokernel f)
          (kernel.condition (cokernel.π f)) (Abelian.image.fac f))
      mono_f := inferInstance
      epi_g := inferInstance }
  exact hS.splittingOfProjective

/-- **Actual projective image and cokernel objects supply the original inverse.**
The earned image retraction $Y\to\operatorname{im}f$ followed by the section
$\operatorname{im}f\to X$ gives $g_f:Y\to X$.

Source: derived here. -/
def generalizedInverseOfProjectiveImageCokernel
    [Projective (Abelian.image f)] [Projective (cokernel f)] : Y ⟶ X :=
  (imageCokernelSplittingOfProjectiveCokernel f).r ≫
    Projective.factorThru (𝟙 (Abelian.image f)) (Abelian.factorThruImage f)

/-- **The actual projective inverse fixes the original differential under insertion.**
For the two projective original objects, $f\,;\,g_f\,;\,f=f$.

Source: derived here. -/
@[reassoc]
lemma generalizedInverseOfProjectiveImageCokernel_outer
    [Projective (Abelian.image f)] [Projective (cokernel f)] :
    f ≫ generalizedInverseOfProjectiveImageCokernel f ≫ f = f := by
  let e := Abelian.factorThruImage f
  let m := Abelian.image.ι f
  let r := (imageCokernelSplittingOfProjectiveCokernel f).r
  let s := Projective.factorThru (𝟙 (Abelian.image f)) e
  have hfac : e ≫ m = f := Abelian.image.fac f
  have hmr : m ≫ r = 𝟙 (Abelian.image f) :=
    (imageCokernelSplittingOfProjectiveCokernel f).f_r
  have hse : s ≫ e = 𝟙 (Abelian.image f) := Projective.factorThru_comp (𝟙 _) e
  change f ≫ (r ≫ s) ≫ f = f
  calc
    f ≫ (r ≫ s) ≫ f = (e ≫ m) ≫ (r ≫ s) ≫ (e ≫ m) :=
      congrArg (fun h : X ⟶ Y => h ≫ (r ≫ s) ≫ h) hfac.symm
    _ = e ≫ (m ≫ r) ≫ s ≫ e ≫ m := by simp only [Category.assoc]
    _ = e ≫ s ≫ e ≫ m := by rw [hmr]; simp only [Category.id_comp]
    _ = e ≫ (s ≫ e) ≫ m := by simp only [Category.assoc]
    _ = e ≫ m := by rw [hse]; simp only [Category.id_comp]
    _ = f := hfac

/-- **The actual projective generalized inverse is reflexive.** The same
section and retraction satisfy $g_f\,;\,f\,;\,g_f=g_f$.

Source: derived here. -/
@[reassoc]
lemma generalizedInverseOfProjectiveImageCokernel_inner
    [Projective (Abelian.image f)] [Projective (cokernel f)] :
    generalizedInverseOfProjectiveImageCokernel f ≫ f ≫
      generalizedInverseOfProjectiveImageCokernel f =
      generalizedInverseOfProjectiveImageCokernel f := by
  let e := Abelian.factorThruImage f
  let m := Abelian.image.ι f
  let r := (imageCokernelSplittingOfProjectiveCokernel f).r
  let s := Projective.factorThru (𝟙 (Abelian.image f)) e
  have hfac : e ≫ m = f := Abelian.image.fac f
  have hmr : m ≫ r = 𝟙 (Abelian.image f) :=
    (imageCokernelSplittingOfProjectiveCokernel f).f_r
  have hse : s ≫ e = 𝟙 (Abelian.image f) := Projective.factorThru_comp (𝟙 _) e
  change (r ≫ s) ≫ f ≫ (r ≫ s) = r ≫ s
  calc
    (r ≫ s) ≫ f ≫ (r ≫ s) = (r ≫ s) ≫ (e ≫ m) ≫ (r ≫ s) :=
      congrArg (fun h : X ⟶ Y => (r ≫ s) ≫ h ≫ (r ≫ s)) hfac.symm
    _ = r ≫ (s ≫ e) ≫ (m ≫ r) ≫ s := by simp only [Category.assoc]
    _ = r ≫ s := by rw [hse, hmr]; simp only [Category.id_comp]

end

end CategoryTheory.Abelian

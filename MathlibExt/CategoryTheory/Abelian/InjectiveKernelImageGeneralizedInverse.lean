/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-!
# Actual injective kernel and image objects give a generalized inverse

In an abelian category, let $f:X\to Y$. An injective kernel splits the original
exact sequence $\ker f\to X\twoheadrightarrow\operatorname{im}f$. An injective
image retracts its original inclusion into $Y$. Composing the image retraction
with the section into $X$ gives $g:Y\to X$ satisfying $fgf=f$ and $gfg=g$.
Only injectivity of those two actual objects is required.

Source: derived here.
-/

@[expose] public section

universe u v

namespace CategoryTheory.Abelian

open CategoryTheory.Limits

noncomputable section

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y : C} (f : X ⟶ Y)

/-- **The original kernel vanishes under the image projection.** The actual
maps satisfy $\iota_{\ker f}\,;\,e_f=0$, where $e_f:X\to\operatorname{im}f$
is the original image factorization.

Source: derived here. -/
@[reassoc (attr := simp)]
lemma kernel_ι_factorThruImage_eq_zero : kernel.ι f ≫ Abelian.factorThruImage f = 0 := by
  apply (cancel_mono (Abelian.image.ι f)).1
  rw [Category.assoc, Abelian.image.fac, zero_comp]
  exact kernel.condition f

/-- **An injective kernel splits the original kernel-image sequence.** For
injective $\ker f$, the original short complex
$\ker f\to X\to\operatorname{im}f$ has a splitting whose section
$s_f:\operatorname{im}f\to X$ satisfies $s_f\,;\,e_f=1$.

Source: derived here. -/
def kernelImageSplittingOfInjectiveKernel [Injective (kernel f)] :
    (ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
      (kernel_ι_factorThruImage_eq_zero f)).Splitting := by
  let S := ShortComplex.mk (kernel.ι f) (Abelian.factorThruImage f)
    (kernel_ι_factorThruImage_eq_zero f)
  have hS : S.Exact := S.exact_of_f_is_kernel
    (isKernelOfComp (Abelian.image.ι f) f (kernelIsKernel f)
      (kernel_ι_factorThruImage_eq_zero f) (Abelian.image.fac f))
  exact ShortComplex.Splitting.ofExactOfRetraction S hS
    (Injective.factorThru (𝟙 (kernel f)) (kernel.ι f))
    (Injective.comp_factorThru (𝟙 (kernel f)) (kernel.ι f)) inferInstance

/-- **The earned image section is a right inverse to the original projection.**
For the actual section of the injective-kernel splitting,
$s_f\,;\,e_f=1_{\operatorname{im}f}$.

Source: derived here. -/
@[reassoc (attr := simp)]
lemma kernelImageSplitting_section_projection [Injective (kernel f)] :
    (kernelImageSplittingOfInjectiveKernel f).s ≫ Abelian.factorThruImage f =
      𝟙 (Abelian.image f) :=
  (kernelImageSplittingOfInjectiveKernel f).s_g

/-- **Actual injective kernel and image objects supply an original inverse map.**
For injective $\ker f$ and $\operatorname{im}f$, let
$g_f:Y\to X$ be the actual image-inclusion retraction followed by the earned
section of $X\to\operatorname{im}f$.

Source: derived here. -/
def generalizedInverseOfInjectiveKernelImage
    [Injective (kernel f)] [Injective (Abelian.image f)] : Y ⟶ X :=
  Injective.factorThru (𝟙 (Abelian.image f)) (Abelian.image.ι f) ≫
    (kernelImageSplittingOfInjectiveKernel f).s

/-- **The actual inverse fixes the original morphism under insertion.**
For the two injective original objects, $f\,;\,g_f\,;\,f=f$.

Source: derived here. -/
@[reassoc]
lemma generalizedInverseOfInjectiveKernelImage_outer
    [Injective (kernel f)] [Injective (Abelian.image f)] :
    f ≫ generalizedInverseOfInjectiveKernelImage f ≫ f = f := by
  let e := Abelian.factorThruImage f
  let m := Abelian.image.ι f
  let r := Injective.factorThru (𝟙 (Abelian.image f)) m
  let s := (kernelImageSplittingOfInjectiveKernel f).s
  have hfac : e ≫ m = f := Abelian.image.fac f
  have hmr : m ≫ r = 𝟙 (Abelian.image f) := Injective.comp_factorThru (𝟙 _) m
  have hse : s ≫ e = 𝟙 (Abelian.image f) := kernelImageSplitting_section_projection f
  change f ≫ (r ≫ s) ≫ f = f
  calc
    f ≫ (r ≫ s) ≫ f = (e ≫ m) ≫ (r ≫ s) ≫ (e ≫ m) :=
      congrArg (fun h : X ⟶ Y => h ≫ (r ≫ s) ≫ h) hfac.symm
    _ = e ≫ (m ≫ r) ≫ s ≫ e ≫ m := by simp only [Category.assoc]
    _ = e ≫ s ≫ e ≫ m := by rw [hmr]; simp only [Category.id_comp]
    _ = e ≫ (s ≫ e) ≫ m := by simp only [Category.assoc]
    _ = e ≫ m := by rw [hse]; simp only [Category.id_comp]
    _ = f := hfac

/-- **The actual generalized inverse is already reflexive.** The same
section and retraction satisfy $g_f\,;\,f\,;\,g_f=g_f$.

Source: derived here. -/
@[reassoc]
lemma generalizedInverseOfInjectiveKernelImage_inner
    [Injective (kernel f)] [Injective (Abelian.image f)] :
    generalizedInverseOfInjectiveKernelImage f ≫ f ≫
      generalizedInverseOfInjectiveKernelImage f = generalizedInverseOfInjectiveKernelImage f := by
  let e := Abelian.factorThruImage f
  let m := Abelian.image.ι f
  let r := Injective.factorThru (𝟙 (Abelian.image f)) m
  let s := (kernelImageSplittingOfInjectiveKernel f).s
  have hfac : e ≫ m = f := Abelian.image.fac f
  have hmr : m ≫ r = 𝟙 (Abelian.image f) := Injective.comp_factorThru (𝟙 _) m
  have hse : s ≫ e = 𝟙 (Abelian.image f) := kernelImageSplitting_section_projection f
  change (r ≫ s) ≫ f ≫ (r ≫ s) = r ≫ s
  calc
    (r ≫ s) ≫ f ≫ (r ≫ s) = (r ≫ s) ≫ (e ≫ m) ≫ (r ≫ s) :=
      congrArg (fun h : X ⟶ Y => (r ≫ s) ≫ h ≫ (r ≫ s)) hfac.symm
    _ = r ≫ (s ≫ e) ≫ (m ≫ r) ≫ s := by simp only [Category.assoc]
    _ = r ≫ s := by rw [hse, hmr]; simp only [Category.id_comp]

/-- **An actual generalized inverse exists from the two injective objects.**
For arbitrary $f:X\to Y$ with injective kernel and image, there exists
$g:Y\to X$ with both $fgf=f$ and $gfg=g$.

Source: derived here. -/
lemma exists_generalizedInverse_of_injective_kernel_image
    [Injective (kernel f)] [Injective (Abelian.image f)] :
    ∃ g : Y ⟶ X, f ≫ g ≫ f = f ∧ g ≫ f ≫ g = g :=
  ⟨generalizedInverseOfInjectiveKernelImage f,
    generalizedInverseOfInjectiveKernelImage_outer f,
    generalizedInverseOfInjectiveKernelImage_inner f⟩

end

end CategoryTheory.Abelian

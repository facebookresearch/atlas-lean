/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Preadditive.WeightedCoefficientRetract
public import MathlibExt.CategoryTheory.Preadditive.WeightedKernelFunctorCoherence

/-!
# Actual kernel preservation descends through natural coefficient retracts

Let $F$ be a natural retract of a zero-preserving coefficient functor $G$. If $G$ preserves
the kernel of one original arrow $f$, then $F$ preserves that same kernel. The actual mapped
source kernel under $F$ is a limit: a killed arrow is lifted through the preserved $G$-cone
and projected by the original natural retraction. This constructs preservation without
assuming that $\ker F(f)$ already exists or supplying an expected comparison isomorphism.
The native comparison arrows themselves form an actual arrow retract when target kernels
are indicated.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
variable {F G : C ⥤ D} (r : Retract F G)
variable {X Y : C} (f : X ⟶ Y) [HasKernel f]

/-- **The actual mapped original kernel cone is limit under the smaller coefficient functor.**
For zero-preserving $F,G:C\to D$, a natural retract $F\triangleleft G$, and an
original $f:X\to Y$ with a kernel preserved by $G$, the fork with point $F(\ker f)$
and original inclusion $F(\iota_f)$ is limit. Lifts are obtained through $G(\ker f)$
and the given retraction; no target kernel or expected comparison is assumed.

Source: derived here.
-/
def mappedOriginalKernelFork_coefficientRetract
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair f 0) G] :
    IsLimit (KernelFork.ofι (F.map (kernel.ι f))
      (by rw [← F.map_comp, kernel.condition, F.map_zero])) := by
  let hG := isLimitOfHasKernelOfPreservesLimit G f
  let liftG : ∀ {Z : D} (h : Z ⟶ F.obj X) (_ : h ≫ F.map f = 0),
      { u : Z ⟶ G.obj (kernel f) // u ≫ G.map (kernel.ι f) = h ≫ r.i.app X } :=
    fun {Z} h hh => KernelFork.IsLimit.lift' hG (h ≫ r.i.app X) (by
      rw [Category.assoc, ← r.i.naturality f, ← Category.assoc, hh, zero_comp])
  refine KernelFork.IsLimit.ofι (F.map (kernel.ι f))
    (by rw [← F.map_comp, kernel.condition, F.map_zero])
    (fun {Z} h hh => (liftG h hh).1 ≫ r.r.app (kernel f)) ?_ ?_
  · intro Z h hh
    change ((liftG h hh).1 ≫ r.r.app (kernel f)) ≫ F.map (kernel.ι f) = h
    calc
      ((liftG h hh).1 ≫ r.r.app (kernel f)) ≫ F.map (kernel.ι f) =
          (liftG h hh).1 ≫ (G.map (kernel.ι f) ≫ r.r.app X) := by
        rw [Category.assoc, ← r.r.naturality (kernel.ι f)]
      _ = ((liftG h hh).1 ≫ G.map (kernel.ι f)) ≫ r.r.app X :=
        (Category.assoc _ _ _).symm
      _ = (h ≫ r.i.app X) ≫ r.r.app X := by rw [(liftG h hh).2]
      _ = h := by rw [Category.assoc, Retract.retract_app, Category.comp_id]
  · intro Z h hh m hm
    have hmG : (m ≫ r.i.app (kernel f)) ≫ G.map (kernel.ι f) = h ≫ r.i.app X := by
      rw [Category.assoc, ← r.i.naturality (kernel.ι f), ← Category.assoc, hm]
    have hu : m ≫ r.i.app (kernel f) = (liftG h hh).1 := by
      apply Fork.IsLimit.hom_ext hG
      change (m ≫ r.i.app (kernel f)) ≫ G.map (kernel.ι f) =
        (liftG h hh).1 ≫ G.map (kernel.ι f)
      rw [hmG, (liftG h hh).2]
    calc
      m = m ≫ (r.i.app (kernel f) ≫ r.r.app (kernel f)) := by
        rw [Retract.retract_app, Category.comp_id]
      _ = (m ≫ r.i.app (kernel f)) ≫ r.r.app (kernel f) :=
        (Category.assoc _ _ _).symm
      _ = (liftG h hh).1 ≫ r.r.app (kernel f) := by rw [hu]

/-- **Preservation of an actual kernel descends through a natural coefficient retract.**
For a natural retract $F\triangleleft G$ of coefficient functors between categories with
zero morphisms, let $f$ have an original kernel preserved by the zero-preserving $G$.
Then $F$ preserves that kernel. Its zero preservation and mapped limit cone are earned;
no kernel existence or preservation is assumed in the smaller target image.

Source: derived here.
-/
theorem preservesKernel_coefficientRetract [G.PreservesZeroMorphisms]
    [PreservesLimit (parallelPair f 0) G] : PreservesLimit (parallelPair f 0) F := by
  letI : F.PreservesZeroMorphisms := coefficientRetract_preservesZero r
  apply preservesLimit_of_preserves_limit_cone (kernelIsKernel f)
  exact (KernelFork.isLimitMapConeEquiv
    (KernelFork.ofι (kernel.ι f) (kernel.condition f)) F).symm
      (mappedOriginalKernelFork_coefficientRetract r f)

/-- **The actual coefficient components induce a retract of the native kernel objects.**
For zero-preserving $F,G:C\to D$, an original arrow $f$ and its indicated image kernels,
a natural retract $F\triangleleft G$ gives $\ker Ff\triangleleft\ker Gf$.
The two maps are the existing native kernel maps of the original retraction components.

Source: derived here.
-/
def coefficientKernelRetract [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [HasKernel (F.map f)] [HasKernel (G.map f)] :
    Retract (kernel (F.map f)) (kernel (G.map f)) where
  i := kernel.map (F.map f) (G.map f) (r.i.app X) (r.i.app Y) (r.i.naturality f)
  r := kernel.map (G.map f) (F.map f) (r.r.app X) (r.r.app Y) (r.r.naturality f)
  retract := by
    apply (cancel_mono (kernel.ι (F.map f))).mp
    simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
      Retract.retract_app, Category.comp_id, Category.id_comp]

/-- **The native kernel comparisons form an actual arrow retract.**
For a natural retract $F\triangleleft G$ preserving zero morphisms and an original arrow
$f$ with the indicated source and image kernels, the comparison $F(\ker f)\to\ker Ff$
is a retract of $G(\ker f)\to\ker Gf$. The original component maps and the already
proved native comparison naturality supply both arrow squares and both retraction identities.

Source: derived here.
-/
def coefficientKernelComparisonRetractArrow
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [HasKernel (F.map f)] [HasKernel (G.map f)] :
    RetractArrow (kernelComparison f F) (kernelComparison f G) where
  i := Arrow.homMk (r.i.app (kernel f)) (coefficientKernelRetract r f).i
    (kernelComparison_natTrans f F G r.i).symm
  r := Arrow.homMk (r.r.app (kernel f)) (coefficientKernelRetract r f).r
    (kernelComparison_natTrans f G F r.r).symm
  retract := by
    apply Arrow.hom_ext
    · exact Retract.retract_app r (kernel f)
    · exact (coefficientKernelRetract r f).retract

end CategoryTheory.Limits.WeightedKernel

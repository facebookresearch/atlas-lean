/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-!
# Composition of kernel and cokernel preservation

Let $\mathcal C$, $\mathcal D$, and $\mathcal E$ be categories with zero morphisms. If
$F:\mathcal C\to\mathcal D$ and $G:\mathcal D\to\mathcal E$ preserve zero morphisms, kernels,
and cokernels, then $GF$ preserves kernels and cokernels. The mapped parallel pair for $f$ and
$0$ is isomorphic to the parallel pair for $F(f)$ and $0$.

Source: derived here.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v u' v' u'' v''

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
variable {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D]
variable {E : Type u''} [Category.{v''} E] [HasZeroMorphisms E]

/-- Let $F:\mathcal C\to\mathcal D$ and $G:\mathcal D\to\mathcal E$ be functors between categories
with zero morphisms. If both preserve zero morphisms, kernels and cokernels, then their
composite $GF$ preserves kernels and cokernels.

Source: derived here.
-/
instance preservesHomology_comp (F : C ⥤ D) (G : D ⥤ E)
    [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]
    [F.PreservesHomology] [G.PreservesHomology] : (F ⋙ G).PreservesHomology where
  preservesKernels {X Y} f := by
    letI : PreservesLimit (parallelPair f (0 : X ⟶ Y)) F :=
      PreservesHomology.preservesKernel F f
    letI : PreservesLimit (parallelPair (F.map f) (0 : F.obj X ⟶ F.obj Y)) G :=
      PreservesHomology.preservesKernel G (F.map f)
    let e : parallelPair f (0 : X ⟶ Y) ⋙ F ≅
        parallelPair (F.map f) (0 : F.obj X ⟶ F.obj Y) := by
      have e := diagramIsoParallelPair (parallelPair f (0 : X ⟶ Y) ⋙ F)
      change parallelPair f (0 : X ⟶ Y) ⋙ F ≅ parallelPair (F.map f) (F.map 0) at e
      simpa only [F.map_zero] using e
    letI : PreservesLimit (parallelPair f (0 : X ⟶ Y) ⋙ F) G :=
      preservesLimit_of_iso_diagram G e.symm
    infer_instance
  preservesCokernels {X Y} f := by
    letI : PreservesColimit (parallelPair f (0 : X ⟶ Y)) F :=
      PreservesHomology.preservesCokernel F f
    letI : PreservesColimit (parallelPair (F.map f) (0 : F.obj X ⟶ F.obj Y)) G :=
      PreservesHomology.preservesCokernel G (F.map f)
    let e : parallelPair f (0 : X ⟶ Y) ⋙ F ≅
        parallelPair (F.map f) (0 : F.obj X ⟶ F.obj Y) := by
      have e := diagramIsoParallelPair (parallelPair f (0 : X ⟶ Y) ⋙ F)
      change parallelPair f (0 : X ⟶ Y) ⋙ F ≅ parallelPair (F.map f) (F.map 0) at e
      simpa only [F.map_zero] using e
    letI : PreservesColimit (parallelPair f (0 : X ⟶ Y) ⋙ F) G :=
      preservesColimit_of_iso_diagram G e.symm
    infer_instance

end CategoryTheory.Functor

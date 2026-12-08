/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologicalComplexKernels
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Homology of a kernel and the kernel of homology

For a map f : K ⟶ L of complexes in an abelian category, the additive
homology functor gives a canonical comparison Hⁿ(ker f) ⟶ ker(Hⁿ f).
Composing it with the target kernel inclusion gives Hⁿ of the source
kernel inclusion. The comparison is natural in commutative squares
of complex maps and does not require homology to preserve kernels.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type*} {c : ComplexShape I}
  {K L K' L' : HomologicalComplex C c}

/-- The canonical comparison Hⁿ(ker f) ⟶ ker(Hⁿ f) for the additive homology functor. -/
def homologyKernelComparison (f : K ⟶ L) (n : I) :
    (kernel f).homology n ⟶ kernel (homologyMap f n) :=
  kernelComparison f (homologyFunctor C c n)

/-- Composing with the target kernel inclusion recovers homology of the source kernel inclusion. -/
@[reassoc (attr := simp)]
theorem homologyKernelComparison_ι (f : K ⟶ L) (n : I) :
    homologyKernelComparison f n ≫ kernel.ι (homologyMap f n) =
      homologyMap (kernel.ι f) n := kernelComparison_comp_ι _ _

/-- The map between kernels of homology maps induced by a commutative square of complex maps. -/
def homologyKernelMap (f : K ⟶ L) (g : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ g) (n : I) :
    kernel (homologyMap f n) ⟶ kernel (homologyMap g n) :=
  kernel.map _ _ (homologyMap a n) (homologyMap b n) (by
    rw [← homologyMap_comp, w, homologyMap_comp])

/-- The comparison is natural for every square of complex maps. -/
@[reassoc]
theorem homologyKernelComparison_naturality (f : K ⟶ L) (g : K' ⟶ L')
    (a : K ⟶ K') (b : L ⟶ L') (w : f ≫ b = a ≫ g) (n : I) :
    homologyMap (kernel.map f g a b w) n ≫ homologyKernelComparison g n =
      homologyKernelComparison f n ≫ homologyKernelMap f g a b w n := by
  symm
  exact kernelComparison_comp_kernel_map (f := f) (g := g)
    (G := homologyFunctor C c n) (p := a) (q := b) w

/-- A cycle in the kernel complex maps to the corresponding cycle in the ambient complex. -/
@[reassoc]
theorem homologyKernelComparison_cycle (f : K ⟶ L) (n j : I) (hnj : c.next n = j)
    {A : C} (x : A ⟶ (kernel f).X n) (hx : x ≫ (kernel f).d n j = 0) :
    (kernel f).liftCycles x j hnj hx ≫ (kernel f).homologyπ n ≫
        homologyKernelComparison f n ≫ kernel.ι (homologyMap f n) =
      K.liftCycles (x ≫ (kernel.ι f).f n) j hnj
        (by rw [Category.assoc, (kernel.ι f).comm, ← Category.assoc, hx, zero_comp]) ≫
          K.homologyπ n := by
  rw [Category.assoc, Category.assoc, homologyKernelComparison_ι,
    homologyπ_naturality, ← Category.assoc, liftCycles_comp_cyclesMap]

/-- A kernel cycle that bounds in the original complex has zero comparison
even when no boundary in the kernel complex is given. -/
theorem homologyKernelComparison_eq_zero_of_original_boundary
    (f : K ⟶ L) (n j : I) (hnj : c.next n = j)
    {A : C} (x : A ⟶ (kernel f).X n) (hx : x ≫ (kernel f).d n j = 0)
    {m : I} (b : A ⟶ K.X m) (hb : x ≫ (kernel.ι f).f n = b ≫ K.d m n) :
    (kernel f).liftCycles x j hnj hx ≫ (kernel f).homologyπ n ≫
      homologyKernelComparison f n = 0 := by
  apply (cancel_mono (kernel.ι (homologyMap f n))).mp
  rw [zero_comp, Category.assoc, homologyKernelComparison_cycle]
  exact K.liftCycles_homologyπ_eq_zero_of_boundary _ j hnj b hb

end HomologicalComplex

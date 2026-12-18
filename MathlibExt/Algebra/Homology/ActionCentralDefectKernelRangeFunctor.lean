/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ActionCentralLoopNativeDiagram
public import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Actual central-loop kernel/range sequences are additive coefficient functors

The published native short exact diagrams supply a genuine functor on
native action coefficients. Original middle maps earn identity, composition,
addition and faithfulness, with no scalar-linearity assumption on a noncommutative ring.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM vC

namespace MathlibExt.ActionCentralLoop

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M]

local notation "C" => ModuleCat.{vC} R
local notation "A" => (Action.functorCategoryEquivalence C M).functor

/-- **The original central-loop kernel/range diagrams form an actual coefficient functor.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For a ring \(R\), monoid \(M\), and central \(z\), a native action \(X\) is sent
to its published native kernel/range diagram for \(B_z(X)=\rho_X(z)-1\).
Each coefficient \(f:X\to Y\) is sent to the actual original sequence map of \(A(f)\).

Source: derived here.
-/
def centralDefectKernelRangeFunctor (z : M) (hz : ∀ m : M, z * m = m * z) :
    Action C M ⥤ SingleObj M ⥤ ShortComplex C where
  obj X := kernelRangeSequenceDiagram (A.obj X) (centralLoopDiagramDefect z hz X)
  map f := kernelRangeDiagramIntertwiner _ _ (A.map f)
    (centralLoopDiagramDefect_coefficient_square z hz f)
  map_id X := by
    apply NatTrans.ext'
    funext i
    have hS := kernelRangeSequenceDiagram_shortExact (A.obj X)
      (centralLoopDiagramDefect z hz X) i
    letI : Epi ((kernelRangeSequenceDiagram (A.obj X)
      (centralLoopDiagramDefect z hz X)).obj i).g := hS.epi_g
    letI : Mono ((kernelRangeSequenceDiagram (A.obj X)
      (centralLoopDiagramDefect z hz X)).obj i).f := hS.mono_f
    apply sequenceMap_ext_middle
    rfl
  map_comp {X Y Z} f g := by
    apply NatTrans.ext'
    funext i
    have hS := kernelRangeSequenceDiagram_shortExact (A.obj X)
      (centralLoopDiagramDefect z hz X) i
    have hT := kernelRangeSequenceDiagram_shortExact (A.obj Z)
      (centralLoopDiagramDefect z hz Z) i
    letI : Epi ((kernelRangeSequenceDiagram (A.obj X)
      (centralLoopDiagramDefect z hz X)).obj i).g := hS.epi_g
    letI : Mono ((kernelRangeSequenceDiagram (A.obj Z)
      (centralLoopDiagramDefect z hz Z)).obj i).f := hT.mono_f
    apply sequenceMap_ext_middle
    rfl

/-- **The coefficient functor keeps each original middle action map.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(f:X\to Y\) and an actual SingleObj point \(i\), the native kernel/range
diagram map has middle component \(f.\mathrm{hom}:X.V\to Y.V\).

Source: derived here.
-/
theorem centralDefectKernelRangeFunctor_middle (z : M) (hz : ∀ m : M, z * m = m * z)
    {X Y : Action C M} (f : X ⟶ Y) (i : SingleObj M) :
    (((centralDefectKernelRangeFunctor z hz).map f).app i).τ₂ = f.hom := rfl

/-- **Every object of the actual coefficient functor is natively short exact.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(X\) and \(i\), the original range restriction of \(\rho_X(z)-1\) is
surjective; thus the actual kernel/range sequence at \(i\) is short exact.

Source: derived here.
-/
theorem centralDefectKernelRangeFunctor_shortExact (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C M) (i : SingleObj M) :
    (((centralDefectKernelRangeFunctor z hz).obj X).obj i).ShortExact :=
  kernelRangeSequenceDiagram_shortExact (A.obj X) (centralLoopDiagramDefect z hz X) i

/-- **The actual kernel/range coefficient functor is additive.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For central \(z\), the original native action hom groups give
\(\mathrm{KR}_z(f+g)=\mathrm{KR}_z(f)+\mathrm{KR}_z(g)\), by the actual middle maps.
No inferred coefficient-assignment additivity is assumed.

Source: derived here.
-/
instance centralDefectKernelRangeFunctor_additive (z : M) (hz : ∀ m : M, z * m = m * z) :
    (centralDefectKernelRangeFunctor z hz :
      Action C M ⥤ SingleObj M ⥤ ShortComplex C).Additive where
  map_add {X Y} f g := by
    apply NatTrans.ext'
    funext i
    have hS := centralDefectKernelRangeFunctor_shortExact z hz X i
    have hT := centralDefectKernelRangeFunctor_shortExact z hz Y i
    letI : Epi (((centralDefectKernelRangeFunctor z hz).obj X).obj i).g := hS.epi_g
    letI : Mono (((centralDefectKernelRangeFunctor z hz).obj Y).obj i).f := hT.mono_f
    apply sequenceMap_ext_middle
    rfl

/-- **The original middle maps make the kernel/range coefficient functor faithful.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(f,g:X\to Y\), equality of the actual native sequence-diagram maps
implies \(f.\mathrm{hom}=g.\mathrm{hom}\), hence \(f=g\) in the native action category.

Source: derived here.
-/
instance centralDefectKernelRangeFunctor_faithful (z : M) (hz : ∀ m : M, z * m = m * z) :
    (centralDefectKernelRangeFunctor z hz :
      Action C M ⥤ SingleObj M ⥤ ShortComplex C).Faithful where
  map_injective {X Y} {f g} h := by
    apply Action.hom_ext
    exact congrArg (fun φ : (centralDefectKernelRangeFunctor z hz).obj X ⟶
      (centralDefectKernelRangeFunctor z hz).obj Y => (φ.app PUnit.unit).τ₂) h

end MathlibExt.ActionCentralLoop

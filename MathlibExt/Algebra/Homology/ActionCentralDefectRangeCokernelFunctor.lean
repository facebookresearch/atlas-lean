/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ActionCentralDefectKernelRangeFunctor

/-!
# Actual range/cokernel central-loop diagrams retain additive coefficient functor laws

The actual native quotient sequences form a coefficient functor on
native monoid actions. Their original middle components give addition
and faithfulness, while every original quotient row remains short exact.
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

/-- **The actual central-loop range/cokernel diagrams form a coefficient functor.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(R,M,z\) with \(z\) central, each native action \(X\) has its original
native range/cokernel diagram for \(B_z(X)=\rho_X(z)-1\). A native coefficient
\(f:X\to Y\) acts through the published actual sequence map of \(A(f)\).

Source: derived here.
-/
def centralDefectRangeCokernelFunctor (z : M) (hz : ∀ m : M, z * m = m * z) :
    Action C M ⥤ SingleObj M ⥤ ShortComplex C where
  obj X := rangeCokernelSequenceDiagram (A.obj X) (centralLoopDiagramDefect z hz X)
  map f := rangeCokernelDiagramIntertwiner _ _ (A.map f)
    (centralLoopDiagramDefect_coefficient_square z hz f)
  map_id X := by
    apply NatTrans.ext'
    funext i
    have hS := rangeCokernelSequenceDiagram_shortExact (A.obj X)
      (centralLoopDiagramDefect z hz X) i
    letI : Epi ((rangeCokernelSequenceDiagram (A.obj X)
      (centralLoopDiagramDefect z hz X)).obj i).g := hS.epi_g
    letI : Mono ((rangeCokernelSequenceDiagram (A.obj X)
      (centralLoopDiagramDefect z hz X)).obj i).f := hS.mono_f
    apply sequenceMap_ext_middle
    rfl
  map_comp {X Y Z} f g := by
    apply NatTrans.ext'
    funext i
    have hS := rangeCokernelSequenceDiagram_shortExact (A.obj X)
      (centralLoopDiagramDefect z hz X) i
    have hT := rangeCokernelSequenceDiagram_shortExact (A.obj Z)
      (centralLoopDiagramDefect z hz Z) i
    letI : Epi ((rangeCokernelSequenceDiagram (A.obj X)
      (centralLoopDiagramDefect z hz X)).obj i).g := hS.epi_g
    letI : Mono ((rangeCokernelSequenceDiagram (A.obj Z)
      (centralLoopDiagramDefect z hz Z)).obj i).f := hT.mono_f
    apply sequenceMap_ext_middle
    rfl

/-- **The actual quotient-row coefficient functor retains the original middle map.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(f:X\to Y\) and a native SingleObj point \(i\), the middle component
of \(\mathrm{RC}_z(f)_i\) is precisely \(f.\mathrm{hom}\).

Source: derived here.
-/
theorem centralDefectRangeCokernelFunctor_middle (z : M) (hz : ∀ m : M, z * m = m * z)
    {X Y : Action C M} (f : X ⟶ Y) (i : SingleObj M) :
    (((centralDefectRangeCokernelFunctor z hz).map f).app i).τ₂ = f.hom := rfl

/-- **Every original quotient row of the coefficient functor is natively short exact.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(X,i\), the native quotient map by the actual range of \(\rho_X(z)-1\)
is surjective. Its original range/cokernel sequence is therefore short exact.

Source: derived here.
-/
theorem centralDefectRangeCokernelFunctor_shortExact (z : M) (hz : ∀ m : M, z * m = m * z)
    (X : Action C M) (i : SingleObj M) :
    (((centralDefectRangeCokernelFunctor z hz).obj X).obj i).ShortExact :=
  rangeCokernelSequenceDiagram_shortExact (A.obj X) (centralLoopDiagramDefect z hz X) i

/-- **The original range/cokernel coefficient functor is additive.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For the native coefficient sum \(f+g\), the actual quotient-row map is the
sum of the two actual sequence-diagram maps. Native middle components earn this law.

Source: derived here.
-/
instance centralDefectRangeCokernelFunctor_additive (z : M) (hz : ∀ m : M, z * m = m * z) :
    (centralDefectRangeCokernelFunctor z hz :
      Action C M ⥤ SingleObj M ⥤ ShortComplex C).Additive where
  map_add {X Y} f g := by
    apply NatTrans.ext'
    funext i
    have hS := centralDefectRangeCokernelFunctor_shortExact z hz X i
    have hT := centralDefectRangeCokernelFunctor_shortExact z hz Y i
    letI : Epi (((centralDefectRangeCokernelFunctor z hz).obj X).obj i).g := hS.epi_g
    letI : Mono (((centralDefectRangeCokernelFunctor z hz).obj Y).obj i).f := hT.mono_f
    apply sequenceMap_ext_middle
    rfl

/-- **The actual quotient-row coefficient functor is faithful.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(f,g:X\to Y\), their actual middle maps are retained in every row.
Equality of the full native sequence-diagram maps therefore implies \(f=g\).

Source: derived here.
-/
instance centralDefectRangeCokernelFunctor_faithful (z : M) (hz : ∀ m : M, z * m = m * z) :
    (centralDefectRangeCokernelFunctor z hz :
      Action C M ⥤ SingleObj M ⥤ ShortComplex C).Faithful where
  map_injective {X Y} {f g} h := by
    apply Action.hom_ext
    exact congrArg (fun φ : (centralDefectRangeCokernelFunctor z hz).obj X ⟶
      (centralDefectRangeCokernelFunctor z hz).obj Y => (φ.app PUnit.unit).τ₂) h

end MathlibExt.ActionCentralLoop

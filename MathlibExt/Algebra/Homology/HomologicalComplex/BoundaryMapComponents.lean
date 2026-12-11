/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundaryFunctor
public import Mathlib.Algebra.Homology.Embedding.StupidTrunc

/-!
# Boundary-map isomorphisms from incoming differential squares

The incoming differential image realizes the boundary kernel, naturally in a complex morphism.
Isomorphisms of the incoming and middle component maps therefore give an isomorphism of the
boundary map.

A zero degree object has zero boundaries. A stupid truncation also has zero boundaries at a
retained degree whose incoming degree is omitted.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v uI

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {I : Type uI} {c : ComplexShape I} {K L : HomologicalComplex C c}

/-- The boundary map is an isomorphism when the incoming and middle component maps are
isomorphisms. -/
theorem isIso_boundariesMap_of_isIso_components (f : K ⟶ L) (i : I)
    [IsIso (f.f (c.prev i))] [IsIso (f.f i)] : IsIso (boundariesMap f i) := by
  let a := (cyclesImageArrowFunctor (C := C) (c := c) (c.prev i) i).map f
  letI : IsIso a.left := by change IsIso (f.f (c.prev i)); infer_instance
  letI : IsIso a.right := by change IsIso (f.f i); infer_instance
  letI : IsIso a := Arrow.isIso_of_isIso_left_of_isIso_right a
  let eK := incomingImageKernelIso K i
  let eL := incomingImageKernelIso L i
  let m := (Abelian.im (C := C)).map a
  have h : boundariesMap f i = eK.inv ≫ m ≫ eL.hom := by
    apply (cancel_epi eK.hom).1
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact (incomingImageKernelIso_naturality f i).symm
  rw [h]
  infer_instance

/-- A zero degree object has zero incoming boundaries. -/
theorem isZero_boundaries_of_isZero_X (K : HomologicalComplex C c) (i : I)
    (h : IsZero (K.X i)) : IsZero (K.boundaries i) :=
  IsZero.of_mono (kernel.ι (K.homologyπ i) ≫ K.iCycles i) h

/-- Omitting the incoming degree makes the boundaries of the stupid truncation zero. -/
theorem isZero_boundaries_stupidTrunc_of_prev_notMem
    (K : HomologicalComplex C c) {J : Type*} {cJ : ComplexShape J}
    (e : cJ.Embedding c) [e.IsRelIff] (i : I)
    (hprev : ∀ j, e.f j ≠ c.prev i) : IsZero ((K.stupidTrunc e).boundaries i) := by
  have hd : (K.stupidTrunc e).d (c.prev i) i = 0 :=
    (K.isZero_stupidTrunc_X e (c.prev i) hprev).eq_of_src _ _
  letI : IsIso ((K.stupidTrunc e).homologyπ i) :=
    (K.stupidTrunc e).isIso_homologyπ (c.prev i) i rfl hd
  exact isZero_kernel_of_mono _

end HomologicalComplex

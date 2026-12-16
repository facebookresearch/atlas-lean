/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
Author: @toskua, Avocado
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Framed commutative square-zero algebra extensions

A framed square-zero extension of a commutative k-algebra S by an S-module M is a
surjective k-algebra map E→S with square-zero kernel and a specified S-linear
identification of that kernel with M. The S-action on the kernel is multiplication
by any lift of the scalar to E. This condition retains the canonical action for
nonsplit extensions, with no S-algebra structure on E required.

The base ring k lives in an independent universe. The extending algebra, base algebra
and coefficient module retain one common carrier universe.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-- A surjective commutative algebra extension with square-zero kernel, its canonical
base-algebra action, and a fixed linear kernel framing. -/
structure FramedSquareZeroExtension (S : CommAlgCat.{u} k) (M : ModuleCat.{u} ↥S) where
  /-- The extending k-algebra. -/
  E : CommAlgCat.{u} k
  /-- The projection of the extending algebra onto the base. -/
  proj : E ⟶ S
  /-- The actual kernel ideal, identified by `ker_eq`. -/
  ker : Ideal ↥E
  /-- Every base element has a lift in the extending algebra. -/
  proj_surj : Function.Surjective ⇑(proj.hom)
  /-- The named kernel is the ring-homomorphism kernel of the projection. -/
  ker_eq : ker = RingHom.ker proj.hom.toRingHom
  /-- Products of any two elements of the kernel vanish. -/
  sqZero : ker * ker = ⊥
  /-- The canonical base-algebra module structure on the kernel. -/
  kerMod : Module ↥S ↥ker
  /-- Kernel scalar multiplication is multiplication by any lift of the scalar. -/
  smul_eq_lift_mul :
    letI := kerMod
    ∀ (s : ↥S) (x : ↥ker) (lift : ↥E),
      proj.hom lift = s → ((s • x : ↥ker) : ↥E) = lift * (x : ↥E)
  /-- The specified linear identification of the canonical kernel module with M. -/
  kerIso :
    letI := kerMod
    ↥ker ≃ₗ[↥S] M.carrier

/-- Multiplication on the kernel is independent of which scalar lift is chosen. -/
theorem FramedSquareZeroExtension.lift_mul_independent
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S} (e : FramedSquareZeroExtension S M)
    (s : ↥S) (x : ↥e.ker) (lift₁ lift₂ : ↥e.E)
    (h₁ : e.proj.hom lift₁ = s) (h₂ : e.proj.hom lift₂ = s) :
    lift₁ * (x : ↥e.E) = lift₂ * (x : ↥e.E) :=
  (e.smul_eq_lift_mul s x lift₁ h₁).symm.trans (e.smul_eq_lift_mul s x lift₂ h₂)

end CommAlgCat

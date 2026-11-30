/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.SimpleModule.FiniteSimpleModule
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.MonoidAlgebra.Module

-- Endomorphisms of a simple module over a finite field commute.
example {k A V : Type*} [Field k] [Finite k] [Ring A] [Algebra k A] [AddCommGroup V]
    [Module A V] [Module k V] [IsScalarTower k A V] [FiniteDimensional k V] [IsSimpleModule A V]
    (f g : Module.End A V) : f * g = g * f :=
  have : Finite V := Module.finite_of_finite k
  (IsSimpleModule.isField_end (A := A) (V := V)).mul_comm f g

-- The case of a simple representation of a group over `ZMod p`.
example {p : ℕ} [Fact p.Prime] {G V : Type*} [Group G] [AddCommGroup V]
    [Module (MonoidAlgebra (ZMod p) G) V] [Module (ZMod p) V]
    [IsScalarTower (ZMod p) (MonoidAlgebra (ZMod p) G) V] [FiniteDimensional (ZMod p) V]
    [IsSimpleModule (MonoidAlgebra (ZMod p) G) V] :
    IsField (Module.End (MonoidAlgebra (ZMod p) G) V) :=
  have : Finite V := Module.finite_of_finite (ZMod p)
  IsSimpleModule.isField_end

-- A finite simple module over `ℤ`, which is an algebra over no finite field.
example {V : Type*} [AddCommGroup V] [IsSimpleModule ℤ V] [Finite V] :
    IsField (Module.End ℤ V) :=
  IsSimpleModule.isField_end

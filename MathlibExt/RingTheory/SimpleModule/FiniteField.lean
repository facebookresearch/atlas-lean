/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.LittleWedderburn
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Simple modules over finite fields

* `IsSimpleModule.finite_end`: the endomorphisms of a module of finite dimension over a finite field
  form a finite set;
* `IsSimpleModule.isField_end`: the endomorphisms of a simple module of finite dimension over a
  finite field form a field.

The second is Schur's lemma, Mathlib's `Module.End.instDivisionRing`, with Wedderburn's little
theorem, Mathlib's `littleWedderburn`.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Corollary 2.3.8, pp. 31–32.
-/

@[expose] public section

set_option autoImplicit false

/-- **The endomorphisms of a module of finite dimension over a finite field form a finite set.**
Let `A` be an algebra over a finite field `k` and `V` an `A`-module of finite dimension over `k`.
Then `Module.End A V` is finite. -/
theorem IsSimpleModule.finite_end (k : Type*) {A V : Type*} [Field k] [Finite k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [FiniteDimensional k V] : Finite (Module.End A V) :=
  have : Finite (Module.End k V) := Module.finite_of_finite k
  Finite.of_injective _ (LinearMap.restrictScalars_injective (R := k) (S := A) (M := V) (M₂ := V))

/-- **Endomorphisms of a simple module over a finite field form a field.** Let `A` be an algebra
over a finite field `k` and `V` a simple `A`-module of finite dimension over `k`. Then the ring
`Module.End A V` of `A`-linear endomorphisms of `V` is a field; in particular it is commutative.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Corollary 2.3.8 (Wedderburn), pp. 31–32, with Schur's lemma. -/
theorem IsSimpleModule.isField_end (k : Type*) {A V : Type*} [Field k] [Finite k] [Ring A]
    [Algebra k A] [AddCommGroup V] [Module A V] [Module k V] [IsScalarTower k A V]
    [FiniteDimensional k V] [IsSimpleModule A V] : IsField (Module.End A V) :=
  have := IsSimpleModule.finite_end k (A := A) (V := V)
  @Field.toIsField _ (littleWedderburn (Module.End A V))

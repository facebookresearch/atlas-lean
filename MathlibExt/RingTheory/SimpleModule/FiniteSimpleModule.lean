/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.LittleWedderburn
import Mathlib.Data.FunLike.Fintype

/-!
# Endomorphisms of a finite simple module

* `IsSimpleModule.isField_end`: the endomorphisms of a finite simple module form a field.

It is Schur's lemma, Mathlib's `Module.End.instDivisionRing`, with Wedderburn's little
theorem, Mathlib's `littleWedderburn`. It applies in particular to a simple module of finite
dimension over a finite field, which is finite by `Module.finite_of_finite`.

## References

* G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008, version of
  13 February 2012, Theorem 2.1.10 (a) (Schur's lemma), p. 22, and Corollary 2.3.8 (Wedderburn),
  pp. 31–32.
-/

@[expose] public section

set_option autoImplicit false

/-- **The endomorphisms of a finite simple module form a field.** Let `A` be a ring and `V` a finite
simple `A`-module. Then the ring `Module.End A V` of `A`-linear endomorphisms of `V` is a field; in
particular it is commutative. This applies to a simple module of finite dimension over a finite
field.

Source: G. Wiese, *Galois Representations*, lecture notes, Universität Duisburg-Essen, 2008,
version of 13 February 2012, Theorem 2.1.10 (a) (Schur's lemma), p. 22, and Corollary 2.3.8
(Wedderburn), pp. 31–32. -/
theorem IsSimpleModule.isField_end {A V : Type*} [Ring A] [AddCommGroup V] [Module A V]
    [IsSimpleModule A V] [Finite V] : IsField (Module.End A V) :=
  have : Finite (Module.End A V) := FunLike.finite _
  Finite.isDomain_to_isField _

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Defs

/-!
# Seminormal rings in the sense of Swan

A commutative ring `A` is seminormal in the sense of Swan when every pair `u, v` of elements of
`A` with `u ^ 3 = v ^ 2` is the pair `(a ^ 2, a ^ 3)` of some element `a` of `A`.

## Main definitions

* `IsSwanSeminormal`: seminormality in the sense of Swan.

## References

* [M. A. Vitulli, *Weak normality and seminormality*][vitulli2009weak]
-/

@[expose] public section

universe u

/-- **Seminormal ring in the sense of Swan.** A commutative ring $A$ with identity is seminormal
in the sense of Swan when for all $u, v \in A$ with $u^3 = v^2$ there is an $a \in A$ with
$a^2 = u$ and $a^3 = v$. The condition concerns equations in $A$ only: no overring is involved,
and $A$ is not assumed to be reduced.

Source: [M. A. Vitulli, *Weak normality and seminormality* (Definition 2.17,
p. 10)][vitulli2009weak]. -/
def IsSwanSeminormal (A : Type u) [CommRing A] : Prop :=
  ∀ u v : A, u ^ 3 = v ^ 2 → ∃ a : A, a ^ 2 = u ∧ a ^ 3 = v

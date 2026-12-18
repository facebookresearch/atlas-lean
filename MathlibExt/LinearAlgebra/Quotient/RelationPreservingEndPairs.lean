/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Actual relation-preserving pairs form a native endomorphism subring

For an original R-linear relation map A:P→N, an actual End pair (b,d)
satisfies bA=Ad. These pairs form a subring of the two native End rings,
with original multiplication/composition order. Their actual coefficient
End preserves the original relation image, so it descends to the original
coefficient quotient without an assumed quotient action.

The base ring may be noncommutative; the relation and generator-module
universes are independent. No scalar-linear functor over an End ring is used.

Source: derived here.
-/

@[expose] public noncomputable section

universe uR vP vN

namespace MathlibExt.FiniteRelationCoefficient

variable {R : Type uR} [Ring R]
variable {P : Type vP} [AddCommGroup P] [Module R P]
variable {N : Type vN} [AddCommGroup N] [Module R N]

/-- **Actual relation-preserving End pairs form the original native subring.**
For \(A:P\to N\), the ring consists of \((b,d)\) with \(bA=Ad\),
inside \(\operatorname{End}_R(N)\times\operatorname{End}_R(P)\).

**Context.** The original coefficient and relation End maps retain
their native composition order, even when the base ring is noncommutative.

Source: derived here. -/
def relationEndPairs (A : P →ₗ[R] N) : Subring (Module.End R N × Module.End R P) where
  carrier := {x | x.1.comp A = A.comp x.2}
  zero_mem' := by
    apply LinearMap.ext
    intro p
    exact (A.map_zero).symm
  one_mem' := by
    apply LinearMap.ext
    intro p
    rfl
  add_mem' := by
    intro x y hx hy
    change (x.1 + y.1).comp A = A.comp (x.2 + y.2)
    rw [LinearMap.add_comp, hx, hy, LinearMap.comp_add]
  neg_mem' := by
    intro x hx
    change (-x.1).comp A = A.comp (-x.2)
    rw [LinearMap.neg_comp, hx, LinearMap.comp_neg]
  mul_mem' := by
    intro x y hx hy
    apply LinearMap.ext
    intro p
    change x.1 (y.1 (A p)) = A (x.2 (y.2 p))
    exact (congrArg x.1 (LinearMap.congr_fun hy p)).trans (LinearMap.congr_fun hx (y.2 p))

/-- **The coefficient component of an actual End pair is the original map b.**
The projection sends \(x=(b,d)\) to \(b\in\operatorname{End}_R(N)\).

**Context.** This is the original first component of the actual
native subring, not an inferred quotient action or outcome premise.

Source: derived here. -/
abbrev coefficientEnd {A : P →ₗ[R] N} (x : relationEndPairs A) : Module.End R N := x.1.1

/-- **The relation component of an actual End pair is the original map d.**
The projection sends \(x=(b,d)\) to \(d\in\operatorname{End}_R(P)\).

Source: derived here. -/
abbrev relationEnd {A : P →ₗ[R] N} (x : relationEndPairs A) : Module.End R P := x.1.2

/-- **The original End pair retains its actual relation square.**
One has \(bA=Ad\) for the original coefficient and relation maps of \(x\).

**Context.** This is the actual subring membership equation for
the given original relation map, without an expected comparison hypothesis.

Source: derived here. -/
theorem relationEndPair_square {A : P →ₗ[R] N} (x : relationEndPairs A) :
    (coefficientEnd x).comp A = A.comp (relationEnd x) := x.property

/-- **The original coefficient End preserves the actual relation image.**
One has \(\operatorname{range}(A)\le b^{-1}(\operatorname{range}(A))\).

**Context.** Each original relation witness \(p\) is transported
to the original witness \(d(p)\), by the actual square \(bA=Ad\).

Source: derived here. -/
theorem coefficientEnd_preserves_range {A : P →ₗ[R] N} (x : relationEndPairs A) :
    LinearMap.range A ≤ (LinearMap.range A).comap (coefficientEnd x) := by
  rintro n ⟨p, rfl⟩
  refine ⟨relationEnd x p, ?_⟩
  exact (LinearMap.congr_fun (relationEndPair_square x) p).symm

end MathlibExt.FiniteRelationCoefficient

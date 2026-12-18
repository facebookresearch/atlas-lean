/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.RelationPreservingEndPairs

/-!
# Actual relation End pairs act on the original coefficient cokernel

The coefficient component of an actual relation End pair preserves the
original relation image. Native mapQ therefore gives its actual End action
on N/range(A). These actions form a genuine native ring homomorphism,
preserving original addition, identity, multiplication and powers.

Nilpotent and periodic End pairs give the corresponding actual quotient
laws by native ring-homomorphism transport. No expected action is prescribed.

Source: derived here.
-/

@[expose] public noncomputable section

universe uR vP vN

namespace MathlibExt.FiniteRelationCoefficient

variable {R : Type uR} [Ring R]
variable {P : Type vP} [AddCommGroup P] [Module R P]
variable {N : Type vN} [AddCommGroup N] [Module R N]

/-- **An actual relation End pair induces the original coefficient quotient End.**
The map \(\bar b:N/\operatorname{range}(A)\to N/\operatorname{range}(A)\)
sends \([n]\) to \([b(n)]\).

**Context.** Native mapQ uses the actual original relation image
and its proved preservation by the coefficient component \(b\).

Source: derived here. -/
def relationQuotientEnd {A : P →ₗ[R] N} (x : relationEndPairs A) :
    Module.End R (N ⧸ LinearMap.range A) :=
  (LinearMap.range A).mapQ (LinearMap.range A) (coefficientEnd x)
    (coefficientEnd_preserves_range x)

/-- **The actual coefficient quotient End retains each original class.**
One has \(\bar b([n])=[b(n)]\) for every original \(n\in N\).

Source: derived here. -/
@[simp] theorem relationQuotientEnd_mk {A : P →ₗ[R] N} (x : relationEndPairs A) (n : N) :
    relationQuotientEnd x (Submodule.Quotient.mk n) =
      Submodule.Quotient.mk (coefficientEnd x n) := rfl

/-- **The original End pair quotient action is an earned native ring homomorphism.**
The map \(x\mapsto\bar b_x\) preserves \(0,1,+,\times\)
from the actual relation-pair subring into the native End ring of the original quotient.

**Context.** Every quotient formula is proved on original class
representatives, retaining the native coefficient composition order.

Source: derived here. -/
def relationQuotientEndRingHom (A : P →ₗ[R] N) :
    relationEndPairs A →+* Module.End R (N ⧸ LinearMap.range A) where
  toFun := relationQuotientEnd
  map_zero' := by
    apply LinearMap.ext
    intro q
    obtain ⟨n, rfl⟩ := (LinearMap.range A).mkQ_surjective q
    rfl
  map_one' := by
    apply LinearMap.ext
    intro q
    obtain ⟨n, rfl⟩ := (LinearMap.range A).mkQ_surjective q
    rfl
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro q
    obtain ⟨n, rfl⟩ := (LinearMap.range A).mkQ_surjective q
    change Submodule.Quotient.mk (coefficientEnd x n + coefficientEnd y n) = _
    exact (LinearMap.range A).mkQ.map_add _ _
  map_mul' := by
    intro x y
    apply LinearMap.ext
    intro q
    obtain ⟨n, rfl⟩ := (LinearMap.range A).mkQ_surjective q
    rfl

/-- **Actual coefficient quotient actions retain the original End-pair powers.**
For every \(k\in\mathbb N\), one has \(\overline{x^k}=\bar b_x^{,k}\).

**Context.** This is the ordinary power law of the earned native
relation-pair ring homomorphism; no new power factory or outcome premise is used.

Source: derived here. -/
theorem relationQuotientEnd_pow {A : P →ₗ[R] N} (x : relationEndPairs A) (k : ℕ) :
    relationQuotientEnd (x ^ k) = (relationQuotientEnd x) ^ k :=
  (relationQuotientEndRingHom A).map_pow x k

/-- **An actual nilpotent End pair gives a nilpotent original quotient End.**
If \(x^k=0\), then \(\bar b_x^{,k}=0\).

**Context.** The input is the actual original relation-pair power
equation; the original quotient End action is already constructed.

Source: derived here. -/
theorem relationQuotientEnd_nilpotent {A : P →ₗ[R] N} (x : relationEndPairs A)
    (k : ℕ) (hk : x ^ k = 0) : (relationQuotientEnd x) ^ k = 0 := by
  rw [← relationQuotientEnd_pow, hk] <;> exact (relationQuotientEndRingHom A).map_zero

/-- **Actual End-pair periodicity is retained by the original quotient action.**
If \(x^{k+p}=x^k\), then \(\bar b_x^{,k+p}=\bar b_x^{,k}\).

**Context.** The actual original pair equation is mapped by the
native ring homomorphism, preserving the same original quotient object.

Source: derived here. -/
theorem relationQuotientEnd_periodic {A : P →ₗ[R] N} (x : relationEndPairs A)
    (k p : ℕ) (hp : x ^ (k + p) = x ^ k) :
    (relationQuotientEnd x) ^ (k + p) = (relationQuotientEnd x) ^ k := by
  simpa only [relationQuotientEnd_pow] using congrArg relationQuotientEnd hp

end MathlibExt.FiniteRelationCoefficient

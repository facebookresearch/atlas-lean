/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Quotient.RelationCoefficientEndAction
public import Mathlib.LinearAlgebra.Pi

/-!
# Original indexed relation-preserving End pairs

The original dependent Pi map carries coupled coefficient/relation End pairs and their ordered ring operations. No finite-index or commutative-ring premise is needed for these maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uI vP vN

namespace MathlibExt.PiRelationCoefficient

open FiniteRelationCoefficient

variable {R : Type uR} [Ring R] {I : Type uI}
variable {P : I → Type vP} [∀ i, AddCommGroup (P i)] [∀ i, Module R (P i)]
variable {N : I → Type vN} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]

/-- **Actual indexed relation-preserving End pair.**

Let R be a ring, I an index type, P_i,N_i be R-modules and A_i:P_i→_R N_i. A relation pair
x_i=(b_i,d_i) obeys b_i∘A_i=A_i∘d_i. The component carrier universes and the ring/index universes
are independent.

The pair Φ(x) has coefficient Π_i b_i and relation Π_i d_i on the original A_Π=Π_i A_i.

Source: derived here.
-/
def piRelationPair (A : ∀ i, P i →ₗ[R] N i) (x : ∀ i, relationEndPairs (A i)) :
    relationEndPairs (LinearMap.piMap A) :=
  ⟨(LinearMap.piMap (fun i => coefficientEnd (x i)),
    LinearMap.piMap (fun i => relationEnd (x i))), by
    change (LinearMap.piMap (fun i => coefficientEnd (x i))).comp (LinearMap.piMap A) =
      (LinearMap.piMap A).comp (LinearMap.piMap (fun i => relationEnd (x i)))
    apply LinearMap.ext
    intro p
    funext i
    exact LinearMap.congr_fun (relationEndPair_square (x i)) (p i)⟩

/-- **Indexed relation pair retains every coefficient coordinate.**

Let R be a ring, I an index type, P_i,N_i be R-modules and A_i:P_i→_R N_i. A relation pair
x_i=(b_i,d_i) obeys b_i∘A_i=A_i∘d_i. The component carrier universes and the ring/index universes
are independent.

For n∈Π_i N_i, coefficientEnd(Φ(x))(n)_i=b_i(n_i).

Source: derived here.
-/
@[simp]
theorem piRelationPair_coefficient (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) (n : ∀ i, N i) (i : I) :
    coefficientEnd (piRelationPair A x) n i = coefficientEnd (x i) (n i) := rfl

/-- **The indexed pair map preserves the original ordered ring operations.**

Let R be a ring, I an index type, P_i,N_i be R-modules and A_i:P_i→_R N_i. A relation pair
x_i=(b_i,d_i) obeys b_i∘A_i=A_i∘d_i. The component carrier universes and the ring/index universes
are independent.

Φ:Π_i relationEndPairs(A_i)→+*relationEndPairs(A_Π) is a ring homomorphism. In particular
Φ(xy)=Φ(x)Φ(y), with the native End composition order.

Source: derived here.
-/
def piRelationPairRingHom (A : ∀ i, P i →ₗ[R] N i) :
    (∀ i, relationEndPairs (A i)) →+* relationEndPairs (LinearMap.piMap A) where
  toFun := piRelationPair A
  map_zero' := by
    apply Subtype.ext
    apply Prod.ext <;> apply LinearMap.ext <;> intro p <;> funext i <;> rfl
  map_one' := by
    apply Subtype.ext
    apply Prod.ext <;> apply LinearMap.ext <;> intro p <;> funext i <;> rfl
  map_add' x y := by
    apply Subtype.ext
    apply Prod.ext <;> apply LinearMap.ext <;> intro p <;> funext i <;> rfl
  map_mul' x y := by
    apply Subtype.ext
    apply Prod.ext <;> apply LinearMap.ext <;> intro p <;> funext i <;> rfl

/-- **Ordinary powers of the actual indexed relation pair.**

Let R be a ring, I an index type, P_i,N_i be R-modules and A_i:P_i→_R N_i. A relation pair
x_i=(b_i,d_i) obeys b_i∘A_i=A_i∘d_i. The component carrier universes and the ring/index universes
are independent. Fix k∈ℕ.

Φ((x_i^k)_i)=Φ(x)^k. No commutativity of the component End rings is needed.

Source: derived here.
-/
theorem piRelationPair_pow (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) (k : ℕ) :
    piRelationPair A (fun i => x i ^ k) = (piRelationPair A x) ^ k :=
  (piRelationPairRingHom A).map_pow x k

/-- **Actual quotient End becomes nilpotent from component relation pairs.**

Let R be a ring, I an index type, P_i,N_i be R-modules and A_i:P_i→_R N_i. A relation pair
x_i=(b_i,d_i) obeys b_i∘A_i=A_i∘d_i. The component carrier universes and the ring/index universes
are independent. Fix k∈ℕ and suppose x_i^k=0 for every i.

The original quotient action satisfies relationQuotientEnd(Φ(x))^k=0. The component power hypotheses
are algebraic input, not an assumed comparison isomorphism.

Source: derived here.
-/
theorem piRelationQuotientEnd_nilpotent (A : ∀ i, P i →ₗ[R] N i)
    (x : ∀ i, relationEndPairs (A i)) (k : ℕ) (hk : ∀ i, x i ^ k = 0) :
    relationQuotientEnd (piRelationPair A x) ^ k = 0 := by
  have hx : (x ^ k : ∀ i, relationEndPairs (A i)) = 0 := funext hk
  have hp := congrArg (fun z => (piRelationPairRingHom A) z) hx
  have hpair : (piRelationPair A x) ^ k = 0 := by
    simpa only [map_pow, map_zero] using hp
  exact relationQuotientEnd_nilpotent (piRelationPair A x) k hpair

end MathlibExt.PiRelationCoefficient

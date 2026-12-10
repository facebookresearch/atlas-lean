/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Sequential.TriangularCokernel
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Data.Finsupp.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# The prepend-zero tower on finitely supported vectors

The shift keeps the original finite-support coefficient module. Its
standard product difference has no preimage of a nonzero constant
first-basis-vector sequence, although every finite prefix has an
explicit preimage. Coefficient maps commute with both constructions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace LinearMap.SequentialFinsupp

universe u

variable {R M N : Type u} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

abbrev FinsuppVector (M : Type u) [Zero M] := ℕ →₀ M

def successorEmbedding : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩

def vectorShift : FinsuppVector M →ₗ[R] FinsuppVector M :=
  Finsupp.lmapDomain M R successorEmbedding

@[simp]
theorem vectorShift_zero (v : FinsuppVector M) : vectorShift (R := R) v 0 = 0 := by
  rw [vectorShift, Finsupp.lmapDomain_apply,
    ← Finsupp.embDomain_eq_mapDomain successorEmbedding v]
  exact Finsupp.embDomain_of_notMem_range successorEmbedding v 0
    (by rintro ⟨n, hn⟩; change n + 1 = 0 at hn; omega)

@[simp]
theorem vectorShift_succ (v : FinsuppVector M) (n : ℕ) :
    vectorShift (R := R) v (n + 1) = v n := by
  rw [vectorShift, Finsupp.lmapDomain_apply,
    ← Finsupp.embDomain_eq_mapDomain successorEmbedding v]
  exact Finsupp.embDomain_apply_self successorEmbedding v n

def firstBasisVector (m : M) : FinsuppVector M := Finsupp.single 0 m

def constantFirstBasisVector (m : M) : ℕ → FinsuppVector M := fun _ => firstBasisVector m

def standardDifference : (ℕ → FinsuppVector M) →ₗ[R] (ℕ → FinsuppVector M) :=
  -LinearMap.SequentialTriangular.reverseDifference (vectorShift (R := R) (M := M))

@[simp]
theorem standardDifference_apply (x : ℕ → FinsuppVector M) (n : ℕ) :
    standardDifference (R := R) x n = x n - vectorShift (R := R) (x (n + 1)) := by
  change -(vectorShift (R := R) (x (n + 1)) - x n) = _
  exact neg_sub _ _

theorem backwardChain_zero (x : ℕ → FinsuppVector M)
    (hx : ∀ n, vectorShift (R := R) (x (n + 1)) = x n) : ∀ n, x n = 0 := by
  have hcoord : ∀ k n : ℕ, x n k = 0 := by
    intro k
    induction k with
    | zero =>
        intro n
        simpa only [vectorShift_zero] using
          (congrArg (fun v : FinsuppVector M => v 0) (hx n)).symm
    | succ k ih =>
        intro n
        calc
          x n (k + 1) = x (n + 1) k := by
            simpa only [vectorShift_succ] using
              (congrArg (fun v : FinsuppVector M => v (k + 1)) (hx n)).symm
          _ = 0 := ih (n + 1)
  intro n
  ext k
  exact hcoord k n

/-- Every proposed solution forces each coordinate of its first actual
finitely supported vector to equal the nonzero coefficient. -/
theorem constantFirstBasisVector_not_range (m : M) (hm : m ≠ 0) :
    constantFirstBasisVector m ∉ LinearMap.range (standardDifference (R := R)) := by
  rintro ⟨x, hx⟩
  have hzero : ∀ n, x n 0 = m := by
    intro n
    have h := congrArg (fun z : ℕ → FinsuppVector M => z n 0) hx
    simpa [constantFirstBasisVector, firstBasisVector, Finsupp.sub_apply] using h
  have hsucc : ∀ n k, x n (k + 1) = x (n + 1) k := by
    intro n k
    have h := congrArg (fun z : ℕ → FinsuppVector M => z n (k + 1)) hx
    have hs : x n (k + 1) - x (n + 1) k = 0 := by
      simpa [constantFirstBasisVector, firstBasisVector, Finsupp.sub_apply] using h
    exact sub_eq_zero.mp hs
  have hcoord : ∀ k n, x n k = m := by
    intro k
    induction k with
    | zero => exact hzero
    | succ k ih =>
        intro n
        exact (hsucc n k).trans (ih (n + 1))
  let k := (x 0).support.sup id + 1
  have hk : k ∉ (x 0).support := by
    intro h
    have hle : k ≤ (x 0).support.sup id := Finset.le_sup h
    dsimp only [k] at hle
    omega
  have hz : x 0 k = 0 := by
    by_contra h
    exact hk (Finsupp.mem_support_iff.mpr h)
  exact hm ((hcoord k 0).symm.trans hz)

def finiteVector (m : M) (k : ℕ) : FinsuppVector M :=
  Finsupp.onFinset (Finset.range k) (fun j => if j < k then m else 0) (by
    intro j hj
    by_cases h : j < k
    · exact Finset.mem_range.mpr h
    · simp only [if_neg h] at hj
      exact False.elim (hj rfl))

@[simp]
theorem finiteVector_apply (m : M) (k j : ℕ) :
    finiteVector m k j = if j < k then m else 0 := rfl

def finitePrefixSolution (m : M) (k : ℕ) : ℕ → FinsuppVector M :=
  fun n => finiteVector m (k - n)

/-- These are solutions of the same standard difference at every
index strictly below the chosen finite cutoff. -/
theorem finitePrefixSolution_difference (m : M) (k n : ℕ) (hn : n < k) :
    standardDifference (R := R) (finitePrefixSolution m k) n = firstBasisVector m := by
  ext j
  cases j with
  | zero =>
      have hk : 0 < k - n := by omega
      simp [finitePrefixSolution, firstBasisVector, hk]
  | succ j =>
      have hj : j + 1 < k - n ↔ j < k - (n + 1) := by omega
      rw [standardDifference_apply]
      simp only [Finsupp.sub_apply, vectorShift_succ]
      change finiteVector m (k - n) (j + 1) -
        finiteVector m (k - (n + 1)) j = firstBasisVector m (j + 1)
      simp only [finiteVector_apply]
      rw [hj]
      simp [firstBasisVector]

def coefficientMap (e : M →ₗ[R] N) : FinsuppVector M →ₗ[R] FinsuppVector N :=
  Finsupp.mapRange.linearMap e

@[simp]
theorem coefficientMap_apply (e : M →ₗ[R] N) (v : FinsuppVector M) (j : ℕ) :
    coefficientMap e v j = e (v j) := rfl

theorem coefficientMap_vectorShift (e : M →ₗ[R] N) :
    (coefficientMap e).comp (vectorShift (R := R)) =
      (vectorShift (R := R)).comp (coefficientMap e) := by
  ext v j
  cases j with
  | zero => simp
  | succ j => simp

@[simp]
theorem coefficientMap_firstBasisVector (e : M →ₗ[R] N) (m : M) :
    coefficientMap e (firstBasisVector m) = firstBasisVector (e m) := by
  ext j
  cases j with
  | zero => simp [firstBasisVector]
  | succ j => simp [firstBasisVector]

theorem coefficientMap_finitePrefixSolution (e : M →ₗ[R] N) (m : M) (k n : ℕ) :
    coefficientMap e (finitePrefixSolution m k n) = finitePrefixSolution (e m) k n := by
  ext j
  by_cases hj : j < k - n
  · simp [finitePrefixSolution, hj]
  · simp [finitePrefixSolution, hj]

end LinearMap.SequentialFinsupp

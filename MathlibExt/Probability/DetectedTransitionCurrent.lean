/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-!
# Detecting arrivals preserves the rank of stationary current

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37.
-/

@[expose] public section

namespace MathlibExt.Probability.DetectedTransitionCurrent
open Matrix Finset

private abbrev Mat (I : Type*) := Matrix I I ℝ

private theorem maximum {I : Type*} [Fintype I] (K : Mat I) (r x : I → ℝ)
    (nn : ∀ i j, 0 ≤ K i j) (rows : ∀ i, ∑ j, K i j = 1)
    (ret : ∀ i, 0 < r i ∧ r i ≤ 1)
    (super : ∀ i, (1 - r i) * (∑ j, K i j * x j) ≤ x i) : ∀ i, 0 ≤ x i := by
  classical
  intro i
  obtain ⟨a, _, least⟩ := univ.exists_min_image x ⟨i, mem_univ _⟩
  have avg : x a ≤ ∑ j, K a j*x j := by
    calc
      x a = ∑ j, K a j*x a := by rw [← sum_mul, rows, one_mul]
      _ ≤ _ := sum_le_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (least j (mem_univ _)) (nn a j))
  have lo := (mul_le_mul_of_nonneg_left avg (sub_nonneg.mpr (ret a).2)).trans (super a)
  have z : 0 ≤ r a*x a := by linarith only [lo]
  exact (nonneg_of_mul_nonneg_right z (ret a).1).trans (least i (mem_univ _))

/-- **Recording the next detected transition preserves the rank of the walk's directed current.**
Take any nonnegative stochastic table on finitely many states. At each arrival, record the
new state with its own probability, strictly positive and at most one. After a miss, walk
again from that state until a report is made. The first-report balance has exactly one
solution and it is a stochastic table. For any real site weights, form the current matrix:
weighted traffic in each direction minus traffic in reverse. In the recorded table use the
old site weights multiplied by their recording probabilities. The entire rank of the current
is unchanged, not just whether the current vanishes. With stationary weights this compares
edge traffic before and after thinning, up to normalization of the sampled law. The walk
need not be reversible, irreducible or invertible, nor must recording probabilities agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, Definition 2.50 and Lemma 2.51, p. 37. Vadhan describes iteration of a walk table. The
current-rank invariant for state-dependent missed arrivals is proved here. -/
theorem currentRank {I : Type*} [Fintype I] [DecidableEq I] (K : Matrix I I ℝ) (r : I → ℝ)
    (nonneg : ∀ i j, 0 ≤ K i j) (rows : ∀ i, ∑ j, K i j = 1) (ret : ∀ i, 0 < r i ∧ r i ≤ 1) :
    let Q := diagonal r
    let M := diagonal (fun i ↦ 1-r i)
    ∃ H : Matrix I I ℝ, H = K*(Q+M*H) ∧ (∀ G, G = K*(Q+M*G) → G = H) ∧
      (∀ i j, 0 ≤ H i j) ∧ (∀ i, ∑ j, H i j = 1) ∧ ∀ p : I → ℝ,
      let P := diagonal p
      let W := diagonal (fun i ↦ p i*r i)
      (W*H-H.transpose*W).rank = (P*K-K.transpose*P).rank := by
  classical
  intro Q M
  let A : Mat I := 1-M*K
  have app (x : I → ℝ) (i : I) : (A *ᵥ x) i = x i-(1-r i)*(∑ j,K i j*x j) := by
    dsimp only [A]; rw [sub_mulVec,one_mulVec,← mulVec_mulVec]
    simp [M, mulVec, dotProduct, mul_assoc, mul_sum]
  have inv : IsUnit A.det := by
    rw [isUnit_iff_ne_zero]; intro hz
    obtain ⟨x,ne,z⟩ := exists_mulVec_eq_zero_iff.mpr hz
    have eq (i) : x i=(1-r i)*(∑ j,K i j*x j) := by
      have h := congrFun z i; rw [app] at h; exact sub_eq_zero.mp h
    have low := maximum K r x nonneg rows ret (fun i ↦ (eq i).ge)
    have high := maximum K r (fun i ↦ -x i) nonneg rows ret (fun i ↦ by simp [← eq i])
    apply ne; funext i; change x i = 0
    exact le_antisymm (by linarith only [high i]) (low i)
  let U := A⁻¹*Q
  have solve : A*U=Q := by dsimp only [U]; rw [← mul_assoc,mul_nonsing_inv A inv,one_mul]
  let H := K*U
  have recu : Q+M*H=U := by
    change (1-M*K)*U=Q at solve
    rw [sub_mul,one_mul,mul_assoc] at solve
    change Q+M*(K*U)=U; rw [← solve,sub_add_cancel]
  have eq : H=K*(Q+M*H) := by rw [recu]
  have unique (G : Mat I) (hG : G=K*(Q+M*G)) : G=H := by
    let V := Q+M*G
    have v : A*V=Q := by
      dsimp only [A]; rw [sub_mul,one_mul,mul_assoc]; change V-M*(K*V)=Q
      rw [show K*V=G from hG.symm]; dsimp [V]; abel
    have t := congrArg (fun X : Mat I ↦ A⁻¹*X) (v.trans solve.symm)
    simp only [← mul_assoc,nonsing_inv_mul A inv,one_mul] at t
    exact hG.trans (congrArg (fun X : Mat I ↦ K*X) t)
  have up (i j : I) : 0 ≤ U i j := by
    apply maximum K r (fun i ↦ U i j) nonneg rows ret _ i
    intro a
    have z := congrArg (fun X : Mat I ↦ X a j) recu
    change Q a j+(M*H) a j=U a j at z
    rw [show (M*H) a j=(1-r a)*(∑ k,K a k*U k j) by rw [diagonal_mul]; rfl] at z
    have q0 : 0 ≤ Q a j := by
      dsimp [Q, diagonal]; split_ifs <;> first | exact (ret a).1.le | exact le_rfl
    linarith only [z,q0]
  let e : I → ℝ := fun _ ↦ 1
  have v : A *ᵥ e = Q *ᵥ e := by
    funext i; rw [app]; simp [Q,e,mulVec,dotProduct,diagonal_apply,rows]
  have sums : U *ᵥ e=e := by
    dsimp only [U]; rw [← mulVec_mulVec,← v,mulVec_mulVec,nonsing_inv_mul A inv,one_mulVec]
  refine ⟨H,eq,unique,fun i j ↦ sum_nonneg (fun k _ ↦ mul_nonneg (nonneg i k) (up k j)),?_,?_⟩
  · intro i
    have z : H *ᵥ e=K *ᵥ e := by dsimp only [H]; rw [← mulVec_mulVec,sums]
    simpa [e,mulVec,dotProduct,rows] using congrFun z i
  · intro p P W
    have qu : IsUnit Q :=
      isUnit_diagonal.mpr (Pi.isUnit_iff.mpr (fun i ↦ isUnit_iff_ne_zero.mpr (ret i).1.ne'))
    have uu : IsUnit U := isUnit_of_mul_isUnit_right (solve ▸ qu : IsUnit (A*U))
    have udet := (isUnit_iff_isUnit_det U).mp uu
    have comm : M*P=P*M := by dsimp [M,P]; simp_rw [diagonal_mul_diagonal]; congr 1; funext i; ring
    have qp : Q*P=W := by dsimp [Q,P,W]; rw [diagonal_mul_diagonal]; congr 1; funext i; ring
    have pq : P*Q=W := by dsimp [Q,P,W]; rw [diagonal_mul_diagonal]
    have product : U.transpose*(P*K-K.transpose*P)*U=W*H-H.transpose*W := by
      calc
        _ = U.transpose*P*H-H.transpose*P*U := by
          rw [show H.transpose = U.transpose*K.transpose from transpose_mul K U]
          change _ = U.transpose*P*(K*U)-(U.transpose*K.transpose)*P*U
          noncomm_ring
        _ = (Q+M*H).transpose*P*H-H.transpose*P*(Q+M*H) := by rw [recu]
        _ = W*H-H.transpose*W := by
          rw [transpose_add,transpose_mul,show Q.transpose=Q from diagonal_transpose _,
            show M.transpose=M from diagonal_transpose _]
          calc
            _ = Q*P*H-H.transpose*(P*Q)+H.transpose*(M*P)*H-H.transpose*(P*M)*H := by
              noncomm_ring
            _ = _ := by rw [qp, pq, comm]; abel
    rw [← product,rank_mul_eq_left_of_isUnit_det _ _ udet,
      rank_mul_eq_right_of_isUnit_det _ _ (by rwa [det_transpose])]

end MathlibExt.Probability.DetectedTransitionCurrent

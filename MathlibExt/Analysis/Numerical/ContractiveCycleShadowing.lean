/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Closed orbits certified by a cycle of balls

An approximate orbit supplies centers and error radii. Local estimates propagate the balls,
so only the return map on the initial ball needs the contraction principle.
-/

public section

open Metric Function
open scoped BigOperators NNReal

namespace MathlibExt.Analysis.Numerical

/-- In a complete metric space, let each of `n` successive maps be Lipschitz on its own
closed ball. Assume that the center defect plus the amplified radius fits in the next radius,
that the last ball fits back inside the first by the same triangle estimate, and that the
product of the Lipschitz constants is less than one. There is a closed orbit in these balls.
For any trajectory starting in the first ball, its distance to this orbit at each phase is
bounded by its return defect divided by the contraction gap, times the prefix product.
In particular, any such closed trajectory agrees with the orbit through phase `n`. -/
theorem exists_closed_orbit_of_ball_cycle {α : Type*} [MetricSpace α] [CompleteSpace α]
    (f : ℕ → α → α) (c : ℕ → α) (r L : ℕ → ℝ≥0) (n : ℕ)
    (hlip : ∀ i < n, LipschitzOnWith (L i) (f i) (closedBall (c i) (r i)))
    (hstep : ∀ i < n, dist (f i (c i)) (c (i + 1)) + (L i : ℝ) * r i ≤ r (i + 1))
    (hclose : dist (c n) (c 0) + (r n : ℝ) ≤ r 0)
    (hprod : (∏ i ∈ Finset.range n, L i) < 1) :
    ∃ u : ℕ → α, u n = u 0 ∧ (∀ i < n, u (i + 1) = f i (u i)) ∧
      (∀ i ≤ n, dist (u i) (c i) ≤ r i) ∧
      ∀ v : ℕ → α, dist (v 0) (c 0) ≤ r 0 → (∀ i < n, v (i + 1) = f i (v i)) →
        (∀ k ≤ n, dist (v k) (u k) ≤ (↑(∏ i ∈ Finset.range k, L i) : ℝ) *
          (dist (v 0) (v n) / (1 - ↑(∏ i ∈ Finset.range n, L i)))) ∧
        (v n = v 0 → ∀ k ≤ n, v k = u k) := by
  let B := closedBall (c 0) (r 0)
  let F (x : α) (k : ℕ) := Nat.rec (motive := fun _ => α) x (fun i y => f i y) k
  have inside (x : B) (k : ℕ) (hk : k ≤ n) : F x k ∈ closedBall (c k) (r k) := by
    induction k with
    | zero => exact x.property
    | succ k ih =>
      have hx := ih (Nat.le_of_succ_le hk)
      have h := (hlip k hk).dist_le_mul _ hx _ (mem_closedBall_self (r k).coe_nonneg)
      apply mem_closedBall.mpr
      calc
        dist (f k (F x k)) (c (k + 1)) ≤
            dist (f k (F x k)) (f k (c k)) + dist (f k (c k)) (c (k + 1)) :=
          dist_triangle _ _ _
        _ ≤ (L k : ℝ) * r k + dist (f k (c k)) (c (k + 1)) :=
          add_le_add_left (h.trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hx)
            (L k).coe_nonneg)) _
        _ ≤ r (k + 1) := by rw [add_comm]; exact hstep k hk
  have compare (x y : B) (k : ℕ) (hk : k ≤ n) :
      dist (F x k) (F y k) ≤ (↑(∏ i ∈ Finset.range k, L i) : ℝ) * dist x y := by
    induction k with
    | zero => simp [F, Subtype.dist_eq]
    | succ k ih =>
      have hk' := Nat.le_of_succ_le hk
      have h := (hlip k hk).dist_le_mul _ (inside x k hk') _ (inside y k hk')
      rw [Finset.prod_range_succ, mul_comm _ (L k), NNReal.coe_mul, mul_assoc]
      exact h.trans (mul_le_mul_of_nonneg_left (ih hk') (L k).coe_nonneg)
  have returns (x : B) : F x n ∈ B := by
    apply mem_closedBall.mpr
    apply (dist_triangle _ (c n) _).trans
    rw [add_comm]
    exact (add_le_add le_rfl (mem_closedBall.mp (inside x n le_rfl))).trans hclose
  let T : B → B := fun x => ⟨F x n, returns x⟩
  have hT : ContractingWith (∏ i ∈ Finset.range n, L i) T :=
    ⟨hprod, LipschitzWith.of_dist_le_mul fun x y => compare x y n le_rfl⟩
  let : Nonempty B := ⟨⟨c 0, mem_closedBall_self (r 0).coe_nonneg⟩⟩
  let : CompleteSpace B := isClosed_closedBall.isComplete.completeSpace_coe
  let p := hT.fixedPoint T
  have hp : T p = p := hT.fixedPoint_isFixedPt
  refine ⟨F p, congrArg Subtype.val hp, fun _ _ => rfl,
    fun i hi => mem_closedBall.mp (inside p i hi), ?_⟩
  intro v hv hrec
  let x : B := ⟨v 0, mem_closedBall.mpr hv⟩
  have agrees (k : ℕ) (hk : k ≤ n) : F x k = v k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change f k (F x k) = v (k + 1)
      rw [ih (Nat.le_of_succ_le hk), hrec k hk]
  have initial := hT.dist_fixedPoint_le x
  change dist x p ≤ dist (v 0) (F x n) / _ at initial
  rw [agrees n le_rfl] at initial
  have bound (k : ℕ) (hk : k ≤ n) :=
    (compare x p k hk).trans (mul_le_mul_of_nonneg_left initial (NNReal.coe_nonneg _))
  refine ⟨fun k hk => ?_, fun hloop k hk => ?_⟩
  · rw [← agrees k hk]
    exact bound k hk
  · have h := bound k hk
    rw [agrees k hk, hloop, dist_self, zero_div, mul_zero] at h
    exact dist_le_zero.mp h

end MathlibExt.Analysis.Numerical

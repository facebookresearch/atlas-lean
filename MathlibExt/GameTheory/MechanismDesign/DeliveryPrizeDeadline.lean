/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! # Choosing a deadline for a success-only delivery prize -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DeliveryPrizeDeadline
open Set

/-- **Net payoff from preparing for a finite series of delivery attempts.** After
paying the up-front cost $x^2/2$, each independent attempt succeeds with probability
$x$ in the closed unit interval. A nonnegative prize is paid just once if any attempt
succeeds. An allowance of $m$ retries means $m+1$ attempts including the first;
there is no further cost for an individual try and no payment on failure.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares unilateral
actions. The delivery attempts, deadline and conditional prize are specified here. -/
def net (m : ℕ) (v x : ℝ) := v * (1 - (1 - x) ^ (m + 1)) - x ^ 2 / 2

/-- **The cheapest face prize for a fixed quality can require a shorter deadline.**
Prescribe any per-attempt success probability $0<e<1$. At each finite nonnegative
retry allowance $m$ exactly one nonnegative prize makes $e$ optimal against all
feasible preparation choices: divide $e$ by $(m+1)(1-e)^m$. Comparing these prize
amounts (not expected payouts), allowance $m$ minimizes them over all allowances
exactly when $(m+1)e≤1≤(m+2)e$. This includes both minimizing allowances at an exact
integer boundary; otherwise the minimizing allowance is unique.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns a player's
incentives. The price comparison across retry allowances is derived here. -/
theorem deadlines (e : ℝ) (target : e ∈ Ioo 0 1) :
    let K := fun m : ℕ => ((m : ℝ) + 1) * (1 - e) ^ m
    let V := fun m => e / K m
    (∀ m v, 0≤v → ((∀ z ∈ Icc (0 : ℝ) 1, net m v z≤net m v e) ↔ v=V m)) ∧
      ∀ m, (∀ j, V m≤V j) ↔ ((m : ℝ) + 1) * e≤1 ∧ 1≤((m : ℝ) + 2) * e := by
  intro K V; have rp := sub_pos.mpr target.2
  have kp m : 0<K m := mul_pos (by positivity) (pow_pos rp m)
  have tangent (a b : ℝ) (na : 0≤a) (nb : 0≤b) (m : ℕ) :
      b ^ (m + 1) + ((m : ℝ) + 1) * b ^ m * (a - b)≤a ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have z := mul_le_mul_of_nonneg_left ih na
      have q := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ m + 1 by positivity) (pow_nonneg nb m))
        (sq_nonneg (a - b))
      simp only [pow_succ, Nat.cast_succ] at z ⊢; nlinarith only [z, q]
  constructor
  · intro m v nn; constructor
    · intro opt; have loc : IsLocalMax (net m v) e := by
        filter_upwards [Ioo_mem_nhds target.1 target.2] with y hy; exact opt y ⟨hy.1.le, hy.2.le⟩
      have id := hasDerivAt_id e
      have miss := ((hasDerivAt_const e (1 : ℝ)).sub id).pow (m + 1)
      have paid := ((hasDerivAt_const e (1 : ℝ)).sub miss).const_mul v
      have z := paid.sub ((id.pow 2).div_const 2)
      have d : HasDerivAt (net m v) (v * K m - e) e := by
        convert z using 1 <;> first | rfl | dsimp [K]; push_cast; ring
      have eq := d.deriv.symm.trans loc.deriv_eq_zero
      exact (eq_div_iff (kp m).ne').2 (by linarith only [eq])
    · rintro rfl z hz; have id : V m * K m=e := div_mul_cancel₀ _ (kp m).ne'
      have t := mul_le_mul_of_nonneg_left (tangent (1 - z) (1 - e) (sub_nonneg.mpr hz.2) rp.le m) nn
      dsimp [K] at id; dsimp [net]
      nlinarith only [t, sq_nonneg (z - e), congrArg (fun x => (z - e) * x) id]
  · intro m; have cmp i j : V i≤V j ↔ K j≤K i := by
      dsimp [V]; rw [div_le_div_iff₀ (kp i) (kp j)]
      exact mul_le_mul_iff_right₀ target.1
    have gap i : K (i + 1) - K i=(1 - e) ^ i * (1 - ((i : ℝ) + 2) * e) := by
      dsimp [K]; rw [pow_succ]; push_cast; ring
    have rise i : K i≤K (i + 1) ↔ ((i : ℝ) + 2) * e≤1 := by
      rw [← sub_nonneg, gap, mul_nonneg_iff_of_pos_left (pow_pos rp i), sub_nonneg]
    have fall i : K (i + 1)≤K i ↔ 1≤((i : ℝ) + 2) * e := by
      rw [← sub_nonpos, gap]; constructor
      · intro h; by_contra! no; exact (mul_pos (pow_pos rp i) (sub_pos.mpr no)).not_ge h
      · intro h; exact mul_nonpos_of_nonneg_of_nonpos (pow_nonneg rp.le _) (sub_nonpos.mpr h)
    constructor
    · intro best; refine ⟨?_, (fall m).1 ((cmp ..).1 (best (m + 1)))⟩
      cases m with
      | zero => simpa using target.2.le
      | succ m => have v := (rise m).1 ((cmp ..).1 (best m)); push_cast; linarith only [v]
    · rintro ⟨lo, hi⟩ j; apply (cmp ..).2; rcases le_or_gt j m with l|l
      · have chain i (h : j + i≤m) : K j≤K (j + i) := by
          induction i with
          | zero => simp
          | succ i ih =>
            apply (ih (by omega)).trans; apply (rise (j + i)).2
            have z : ((j + i : ℕ) : ℝ) + 2≤(m : ℝ) + 1 := by
              exact_mod_cast (show j + i + 2≤m + 1 by omega)
            exact (mul_le_mul_of_nonneg_right z target.1.le).trans lo
        have endpt : j + (m - j)=m := by omega
        simpa only [endpt] using chain (m - j) (by omega)
      · have chain i : K (m + i)≤K m := by
          induction i with
          | zero => simp
          | succ i ih =>
            apply le_trans _ ih; apply (fall (m + i)).2; push_cast
            nlinarith only [hi, mul_nonneg (Nat.cast_nonneg i : (0 : ℝ) ≤ i) target.1.le]
        have endpt : m + (j - m)=j := by omega
        simpa only [endpt] using chain (j - m)

end MathlibExt.GameTheory.DeliveryPrizeDeadline

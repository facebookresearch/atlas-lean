/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # The range of mutually beneficial debt write-downs -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DebtReliefWindow

/-- **Net borrower value conditional on a face amount and an effort probability.** A
project pays $V$ on success and zero on failure. At face amount $k$ between zero and $V$,
the lender collects $k$ on success. Borrower effort $q∈[0,1]$ is the probability of
success and costs $bq^2/2$. A write-down changes the face before effort is chosen; there
is no cash side payment, and the two parties evaluate expected monetary returns.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, gives claims on
limited assets. The borrower's endogenous success effort is defined here. -/
def payoff (V b k q : ℝ) := (V - k) * q - b * q ^ 2 / 2

/-- **Exact write-down window on the declining side of loan receipts.** Assume $V,b>0$.
At each face $k∈[0,V]$ the unique effort is $Q(k)=\min(1,(V-k)/b)$ and the lender receives
$R(k)=kQ(k)$. The receipts-maximizing face is $M=\max(V-b,V/2)$. Starting from
$M<D<V$, a weakly acceptable new face $k$ for the lender lies exactly between
$L=\max(R(D),V-D)$ and $D$, including both ends. The lender strictly gains in the
interior and the borrower strictly gains on every genuine cut. Thus the deepest cut
leaving the lender whole may stop at the old expected repayment rather than the
unconstrained quadratic curve's mirror face $V-D$. Both can bind simultaneously.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.2.1, p. 198, concerns division
of available assets. The effort response and renegotiation window are proved here. -/
theorem writeDown (V b : ℝ) (value : 0 < V) (cost : 0 < b) :
    let Q := fun k : ℝ => min 1 ((V - k) / b); let R := fun k : ℝ => k * Q k
    let M := max (V - b) (V / 2); let I := Set.Icc (0 : ℝ) V
    (∀ k ∈ I, Q k ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1,
      payoff V b k q ≤ payoff V b k (Q k) ∧ (payoff V b k q=payoff V b k (Q k) ↔ q=Q k)) ∧
      M ∈ I ∧ (∀ k ∈ I, R k ≤ R M ∧ (R k=R M ↔ k=M)) ∧ ∀ D ∈ I, M < D → D < V →
        let L := max (R D) (V - D)
        L < D ∧ (∀ k ∈ I, (R D ≤ R k ↔ k ∈ Set.Icc L D) ∧ (R D < R k ↔ k ∈ Set.Ioo L D)) ∧
          ∀ k ∈ Set.Icc L D, k < D → payoff V b D (Q D) < payoff V b k (Q k) := by
  intro Q R M I
  let F := fun k : ℝ => k * (V - k) / b
  have form k (nk : 0 ≤ k) : R k=min k (F k) := by
    dsimp [R, F, Q]; rw [mul_min_of_nonneg _ _ nk, mul_one]; ring
  have best k (hk : k ∈ I) : Q k ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ q ∈ Set.Icc (0 : ℝ) 1,
      payoff V b k q ≤ payoff V b k (Q k) ∧ (payoff V b k q=payoff V b k (Q k) ↔ q=Q k) := by
    have nn : 0 ≤ Q k := le_min zero_le_one (div_nonneg (sub_nonneg.mpr hk.2) cost.le)
    refine ⟨⟨nn, min_le_left ..⟩, ?_⟩; intro q hq; by_cases same : q=Q k
    · simp [same]
    · have sign : 0 ≤ (V - k - b * Q k) * (Q k - q) := by
        rcases le_total 1 ((V - k) / b) with high|low
        · rw [show Q k=1 from min_eq_left high]; apply mul_nonneg _ (sub_nonneg.mpr hq.2)
          linarith only [(le_div_iff₀ cost).1 high]
        · rw [show Q k=(V - k) / b from min_eq_right low]
          have h := div_mul_cancel₀ (V - k) cost.ne'
          rw [show V - k - b * ((V - k) / b)=0 by linarith only [h], zero_mul]
      have lt : payoff V b k q < payoff V b k (Q k) := by
        dsimp [payoff]
        nlinarith only [sign, mul_pos cost (sq_pos_of_ne_zero (sub_ne_zero.mpr same))]
      exact ⟨lt.le, iff_of_false lt.ne same⟩
  have mp : M ∈ I :=
    ⟨le_trans (by linarith : 0 ≤ V / 2) (le_max_right ..), max_le (by linarith) (by linarith)⟩
  have full k (h : V - b ≤ k) : R k=F k := by
    dsimp only [R]; rw [show Q k=(V - k) / b from min_eq_right ((div_le_one cost).2 (by linarith))]
    dsimp [F]; ring
  have gain k D : (F k - F D) * b=(D - k) * (k - (V - D)) := by
    dsimp [F]; field_simp [cost.ne']; ring
  refine ⟨best, mp, ?_, ?_⟩
  · intro k hk; have eq := full M (le_max_left ..); by_cases same : k=M
    · simp [same]
    · have lt : R k < R M := by
        rcases lt_or_gt_of_ne same with low|high
        · rcases le_total (V - b) (V / 2) with l|l
          · have mm : M=V / 2 := max_eq_right l; rw [mm] at eq low; rw [mm, eq, form k hk.1]
            apply lt_of_le_of_lt (min_le_right ..); apply (mul_lt_mul_iff_left₀ cost).1
            nlinarith only [gain k (V / 2), sq_pos_of_ne_zero (sub_ne_zero.mpr low.ne)]
          · have mm : M=V - b := max_eq_left l
            have one : Q M=1 := by dsimp [Q]; simp [mm, div_self cost.ne']
            rw [show R M=M by dsimp [R]; rw [one, mul_one], form k hk.1]
            exact (min_le_left ..).trans_lt low
        · rw [eq, form k hk.1]; apply lt_of_le_of_lt (min_le_right ..)
          apply (mul_lt_mul_iff_left₀ cost).1
          have above : 0 < k - (V - M) := by linarith [le_max_right (V - b) (V / 2)]
          nlinarith only [gain k M, mul_pos (sub_pos.mpr high) above]
      exact ⟨lt.le, iff_of_false lt.ne same⟩
  · intro D hd high dv L
    have half : V / 2 < D := (le_max_right ..).trans_lt high
    have small : V - D < b := by linarith [le_max_left (V - b) (V / 2)]
    have eq := full D (le_of_lt (by linarith : V - b < D))
    have pd : 0 < D := by linarith
    have lp : 0 ≤ L := (sub_nonneg.mpr dv.le).trans (le_max_right ..)
    have shallow : L < D := by
      apply max_lt _ (by linarith); rw [eq]; apply (div_lt_iff₀ cost).2
      nlinarith only [mul_pos pd (sub_pos.mpr small)]
    refine ⟨shallow, ?_, ?_⟩
    · intro k hk; rw [form k hk.1, le_min_iff, lt_min_iff]; have id := gain k D
      have pp : F D ≤ F k ↔ V - D ≤ k ∧ k ≤ D := by
        rw [← sub_nonneg,← mul_nonneg_iff_of_pos_right cost, id, mul_nonneg_iff]; grind
      have ps : F D < F k ↔ V - D < k ∧ k < D := by
        rw [← sub_pos,← mul_pos_iff_of_pos_right cost, id, mul_pos_iff]; grind
      rw [← eq] at pp ps; rw [pp, ps]
      simp only [Set.mem_Icc, Set.mem_Ioo, L, max_le_iff, max_lt_iff]; tauto
    · intro k hk cut; have nk := lp.trans hk.1
      have feasible : k ∈ I := ⟨nk, hk.2.trans hd.2⟩
      have pos : 0 < Q D := lt_min zero_lt_one (div_pos (sub_pos.mpr dv) cost)
      have z := (best k feasible).2 (Q D) (best D hd).1
      apply lt_of_lt_of_le _ z.1; dsimp [payoff]
      nlinarith only [mul_pos pos (sub_pos.mpr cut)]

end MathlibExt.GameTheory.DebtReliefWindow

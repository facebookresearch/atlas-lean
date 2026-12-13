/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Least expected suspension time for a discounted incentive -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ExclusionDurationCost
open Finset

/-- **Discounted severity of a temporary exclusion.** A participant loses a fixed flow of
benefits until reinstatement after $k$ periods. At discount factor $0<d<1$, in units of
the value of permanent exclusion, the loss is $1-d^k$. Zero means immediate return.
The duration is drawn once and runs to completion; the objective counts calendar periods
lost, not discounted periods.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, describes permanent
punishment after deviation. The normalized temporary-exclusion loss is defined here. -/
def severity (d : ℝ) (k : ℕ) := 1 - d ^ k

/-- **Efficient deterrence lotteries use consecutive durations.** Fix a discount factor $d\in(0,1)$.
A finite lottery over nonnegative integer lengths must achieve at least a target between the
discounted losses at $n$ and $n+1$, with interpolation weight $t∈[0,1]$. Minimum expected time away
is $n+t$. It is attained by placing probabilities $1-t,t$ at those two dates. Every feasible lottery
attains the bound exactly when the target is met with equality and no other duration has positive
mass. In particular a target equal to the loss at an integer date has a deterministic optimum.
Durations elsewhere, even if combined with immediate return, require strictly more expected time.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 6.4.5, p. 131, concerns a lasting
punishment. The optimal duration lottery and its equality conditions are proved here. -/
theorem duration (d : ℝ) (disc : d ∈ Set.Ioo 0 1) (n : ℕ) (t : ℝ) (mix : t ∈ Set.Icc 0 1) :
    let F := severity d; let target := (1 - t) * F n + t * F (n + 1)
    let E := fun (s : Finset ℕ) (w : ℕ → ℝ) => ∑ k ∈ s, w k * (k : ℝ)
    let B := fun (s : Finset ℕ) (w : ℕ → ℝ) => ∑ k ∈ s, w k * F k
    let ok := fun s w => (∀ k ∈ s, 0 ≤ w k) ∧ (∑ k ∈ s, w k)=1 ∧ target ≤ B s w
    IsLeast {v | ∃ s w, ok s w ∧ E s w=v} (n + t) ∧ ∀ s w, ok s w →
      (E s w=(n : ℝ) + t ↔ B s w=target ∧ ∀ k ∈ s, 0 < w k → k=n ∨ k=n + 1) := by
  classical
  intro F target E B ok
  let m := fun i : ℕ => d ^ i * (1 - d)
  have pos i : 0 < m i := mul_pos (pow_pos disc.1 _) (sub_pos.mpr disc.2)
  have anti : StrictAnti m := fun _ _ h => mul_lt_mul_of_pos_right
    (pow_lt_pow_right_of_lt_one₀ disc.1 disc.2 h) (sub_pos.mpr disc.2)
  have delta i : F (i + 1) - F i=m i := by dsimp [F, severity, m]; rw [pow_succ]; ring
  let line := fun k : ℕ => F n + ((k : ℝ) - n) * m n
  have lineN : line n=F n := by simp [line]
  have lineS : line (n + 1)=F (n + 1) := by dsimp [line]; push_cast; linarith only [delta n]
  have bound k : F k ≤ line k ∧ (F k=line k ↔ k=n ∨ k=n + 1) := by
    by_cases same : k=n ∨ k=n + 1
    · rcases same with rfl|rfl <;> simp [lineN, lineS]
    · suffices lt : F k < line k by exact ⟨lt.le, iff_of_false lt.ne same⟩
      rcases lt_or_gt_of_ne (fun e => same (Or.inl e)) with below|above
      · have total := sum_Ico_sub F below.le; simp_rw [delta] at total
        have less := sum_lt_sum (s := Ico k n) (f := fun _ => m n) (g := m)
          (fun j hj => (anti (mem_Ico.mp hj).2).le) ⟨k, mem_Ico.mpr ⟨le_rfl, below⟩, anti below⟩
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub below.le] at less
        dsimp [line]; linarith only [total, less]
      · have beyond : n + 1 < k := by omega
        have total := sum_Ico_sub F above.le; simp_rw [delta] at total
        have less := sum_lt_sum (s := Ico n k) (f := m) (g := fun _ => m n)
          (fun j hj => anti.antitone (mem_Ico.mp hj).1)
          ⟨n + 1, mem_Ico.mpr ⟨by omega, beyond⟩, anti (by omega)⟩
        rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub above.le] at less
        dsimp [line]; linarith only [total, less]
  have T : target=F n + t * m n := by dsimp [target]; linear_combination t * delta n
  have proof s w (h : ok s w) : n + t ≤ E s w ∧
      (E s w=(n : ℝ) + t ↔ B s w=target ∧ ∀ k ∈ s, 0 < w k → k=n ∨ k=n + 1) := by
    obtain ⟨nw, mass, goal⟩ := h
    let err := fun k => w k * (line k - F k)
    have pe k (mem : k ∈ s) : 0 ≤ err k := mul_nonneg (nw k mem) (sub_nonneg.mpr (bound k).1)
    have diff : ∑ k ∈ s, err k=F n + (E s w - n) * m n - B s w := by
      dsimp [err, line, E, B]; have expand k : w k * (F n + ((k : ℝ) - n) * m n - F k)=
          w k * F n + (w k * k) * m n - w k * ((n : ℝ) * m n) - w k * F k := by ring
      simp_rw [expand]; rw [sum_sub_distrib, sum_sub_distrib, sum_add_distrib,← sum_mul,← sum_mul,
        ← sum_mul, mass]; ring
    have nn := sum_nonneg pe
    have slack : (n + t) * m n ≤ E s w * m n := by linarith only [goal, diff, nn, T]
    refine ⟨(mul_le_mul_iff_left₀ (pos n)).1 slack, ?_⟩
    constructor
    · intro eq; rw [eq] at diff; have z : ∑ k ∈ s, err k=0 := by linarith only [diff, nn, goal, T]
      refine ⟨by linarith only [diff, z, T], ?_⟩; intro k mem positive
      have q := (sum_eq_zero_iff_of_nonneg pe).1 z k mem
      exact (bound k).2.1 (sub_eq_zero.mp ((mul_eq_zero.mp q).resolve_left positive.ne')).symm
    · rintro ⟨eq, supp⟩; have z : ∑ k ∈ s, err k=0 := by
        apply sum_eq_zero; intro k mem; rcases eq_or_lt_of_le (nw k mem) with zero|positive
        · dsimp [err]; rw [← zero, zero_mul]
        · dsimp [err]; rw [(bound k).2.2 (supp k mem positive), sub_self, mul_zero]
      apply mul_right_cancel₀ (pos n).ne'; linarith only [diff, eq, T, z]
  let w := fun k : ℕ => if k=n then 1 - t else t
  let s : Finset ℕ := {n, n + 1}
  have two (f : ℕ → ℝ) : ∑ k ∈ s, f k=f n + f (n + 1) := by simp [s]
  have nn : ∀ k ∈ s, 0 ≤ w k := fun k _ => by dsimp [w]; split_ifs <;> linarith [mix.1, mix.2]
  have ok2 : ok s w := by
    refine ⟨nn, ?_, ?_⟩; · rw [two]; simp [w]
    · dsimp [B, target]; rw [two]; simp [w]
  refine ⟨⟨⟨s, w, ok2, ?_⟩, by rintro _ ⟨s, w, h, rfl⟩; exact (proof s w h).1⟩,
    fun s w h => (proof s w h).2⟩
  dsimp [E]; rw [two]; simp [w]; ring

end MathlibExt.GameTheory.ExclusionDurationCost

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Simultaneous versus serial offers with a disappearing backup -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.WaitlistBatchRegret

/-- **Two-candidate offer returns.** A housing office values filling one place at $V$.
Each of two candidates could accept a timely offer, with marginal probabilities $p,q$
and joint probability $z$. A simultaneous offer fills the place if either accepts, but
duplicate acceptance costs $C$. If offers are serial, the second offer is made only when
the first is refused; it reaches the other candidate in time with independent probability
$d$. The second account sends the first offer to the candidate with availability $p$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.5, p. 291, concerns assigning
scarce places. The timing loss and duplicate compensation are defined here. -/
def returns (V C d p q z : ℝ) := (V * (p + q - z) - C * z, V * (p + d * (q - z)))

/-- **A lottery hedges delay loss against duplicate compensation.** Assume $V,C>0$,
$0<p≤q≤1$, $0≤d<1$. Sending the more available candidate first is the better serial
order. The incremental return of simultaneous offers over that order decreases linearly
in joint availability $z$, crossing zero at $V(1-d)p/(V(1-d)+C)$. Suppose this point
lies strictly between the feasible endpoints $L=\max(0,p+q-1)$ and $H=p$. Let $A$ be
the positive batching advantage at $L$ and $B$ the positive serial advantage at $H$.
Against the best policy informed of $z$, the unique minimax probability of simultaneous
offers is $A/(A+B)$, with worst regret $AB/(A+B)$. Both endpoint laws are least favorable.
The choice is made before seeing either acceptance, not after the first response.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 16.2.5, p. 291, uses a housing
allocation. The partially identified overlap and robust timing rule are derived here. -/
theorem robust (V C d p q : ℝ) (worth : 0 < V) (dup : 0 < C) (delay : d ∈ Set.Ico 0 1)
    (ord : p ≤ q) (cap : q ≤ 1) :
    let L := max 0 (p + q - 1); let H := p; let I := Set.Icc L H
    let v := fun z => (returns V C d p q z).1; let w := fun z => (returns V C d q p z).2
    let D := V * (1 - d) + C; let T := V * (1 - d) * p / D
    let A := v L - w L; let B := w H - v H; let t := A / (A + B)
    let loss := fun θ z : ℝ => max (v z) (w z) - (θ * v z + (1 - θ) * w z)
    T ∈ Set.Ioo L H → (∀ z ∈ I, (returns V C d p q z).2 ≤ w z ∧
      (v z ≥ w z ↔ z ≤ T)) ∧ t ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, IsGreatest (loss θ '' I) (max ((1 - θ) * A) (θ * B))) ∧
      (∀ θ ∈ Set.Icc (0 : ℝ) 1, (∀ z ∈ I, loss θ z ≤ A * B / (A + B)) ↔ θ=t) ∧
      loss t L=A * B / (A + B) ∧ loss t H=A * B / (A + B) ∧ I ⊆ Set.Icc (0 : ℝ) 1 := by
  intro L H I v w D T A B t loss cross
  have late := sub_pos.mpr delay.2; have slope : 0 < D := add_pos (mul_pos worth late) dup
  have threshold : T * D=V * (1 - d) * p := div_mul_cancel₀ _ slope.ne'
  have gap z : v z - w z=D * (T - z) := by
    dsimp [v, w, returns, D] at threshold ⊢; linear_combination -threshold
  have apos : 0 < A := by dsimp only [A]; rw [gap]; exact mul_pos slope (sub_pos.mpr cross.1)
  have bpos : 0 < B := by have e := gap H; nlinarith only [e, mul_pos slope (sub_pos.mpr cross.2)]
  have sum := add_pos apos bpos; have tt : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos apos sum, (div_lt_one sum).2 (by linarith)⟩
  have width := cross.1.trans cross.2; have le : L ∈ I := ⟨le_rfl, width.le⟩
  have he : H ∈ I := ⟨width.le, le_rfl⟩
  have low θ : loss θ L=(1 - θ) * A := by
    dsimp [loss, A]; rw [max_eq_left (by linarith only [apos] : w L ≤ v L)]; ring
  have high θ : loss θ H=θ * B := by
    dsimp [loss, B]; rw [max_eq_right (by linarith only [bpos] : v H ≤ w H)]; ring
  have top θ (box : θ ∈ Set.Icc (0 : ℝ) 1) :
      IsGreatest (loss θ '' I) (max ((1 - θ) * A) (θ * B)) := by
    refine ⟨?_, ?_⟩
    · rcases le_total ((1 - θ) * A) (θ * B) with l|l
      · exact ⟨H, he, (high θ).trans (max_eq_right l).symm⟩
      · exact ⟨L, le, (low θ).trans (max_eq_left l).symm⟩
    · rintro _ ⟨z, hz, rfl⟩; have dec a b (ab : a ≤ b) : v b - w b ≤ v a - w a := by
        rw [gap, gap]; exact mul_le_mul_of_nonneg_left (sub_le_sub_left ab _) slope.le
      dsimp [loss]; rcases le_or_gt (v z) (w z) with s|s
      · rw [max_eq_right s]; apply le_trans _ (le_max_right ..); dsimp [B]
        linarith only [mul_le_mul_of_nonneg_left (dec z H hz.2) box.1]
      · rw [max_eq_left s.le]; apply le_trans _ (le_max_left ..); dsimp [A]
        linarith only [mul_le_mul_of_nonneg_left (dec L z hz.1) (sub_nonneg.mpr box.2)]
  have left : (1 - t) * A=A * B / (A + B) := by dsimp only [t]; field_simp [sum.ne']; ring
  have right : t * B=A * B / (A + B) := by dsimp only [t]; ring
  refine ⟨?_, tt, top, ?_, (low t).trans left, (high t).trans right, ?_⟩
  · intro z _; constructor
    · dsimp [w, returns]; nlinarith only [mul_nonneg (mul_pos worth late).le (sub_nonneg.mpr ord)]
    · have g := gap z; constructor
      · intro h; by_contra! lt; nlinarith only [g, h, mul_pos slope (sub_pos.mpr lt)]
      · intro h; linarith only [g, mul_nonneg slope.le (sub_nonneg.mpr h)]
  · intro θ box; constructor
    · intro safe; have a := safe L le; have b := safe H he
      rw [low,← left] at a; rw [high,← right] at b
      exact le_antisymm ((mul_le_mul_iff_left₀ bpos).1 b)
        (by linarith only [(mul_le_mul_iff_left₀ apos).1 a])
    · rintro rfl z hz; have e := (top t ⟨tt.1.le, tt.2.le⟩).2 (show loss t z ∈ _ from ⟨z, hz, rfl⟩)
      simpa [left, right] using e
  · intro z hz; exact ⟨(le_max_left ..).trans hz.1, hz.2.trans (ord.trans cap)⟩

end MathlibExt.GameTheory.WaitlistBatchRegret

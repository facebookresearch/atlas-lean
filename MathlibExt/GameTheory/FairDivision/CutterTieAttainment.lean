/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! # Nonattainment in continuous cut and choose -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CutterTieAttainment

/-- **Expected value to a cutter facing a known switching cut.** The cutter's value of
$[a,b]$ is $f(b)-f(a)$ on the unit interval. Below the chooser's median $m$ the cutter
keeps the left piece; above $m$ it keeps the right piece. Exactly at $m$ it keeps the
left piece with probability $p$. Thus the value at that single point is the weighted
mean of the two one-sided values there. The randomization is over the tie, not the cut.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, considers interval
division by individual values. The cutter's payoff at a randomized tie is defined here. -/
def payoff (f : ℝ → ℝ) (m p x : ℝ) := if x < m then f x - f 0 else if m < x then f 1 - f x
  else p * (f m - f 0) + (1 - p) * (f 1 - f m)

/-- **Supremum, existence and localization of best cuts.** Assume the cumulative value
is continuous on the real line and strictly increasing on $[0,1]$, with $0<m<1$ and
$0≤p≤1$. Write $L,R$ for the two piece values at the median. The supremum of the cutter's
expected payoff is $M=\max(L,R)$. A best cut must be the median; it exists precisely if
the pieces tie, or the tie rule assigns the more valuable piece with certainty. For any
positive $d$ no larger than the distances to either endpoint, all cuts at least $d$ from
the median lie below the supremum by a common strictly positive amount. Thus arbitrarily
good cuts exist even without a maximizer, but cannot remain away from the median.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 11.1.1, p. 194, discusses interval
shares. The one-sided suprema, tie attainment and localization are proved here. -/
theorem optimum (f : ℝ → ℝ) (cont : Continuous f) (inc : StrictMonoOn f (Set.Icc 0 1))
    (m p : ℝ) (mid : m ∈ Set.Ioo 0 1) (prob : p ∈ Set.Icc 0 1) :
    let L := f m - f 0; let R := f 1 - f m; let M := max L R
    let cuts := {y | ∃ x ∈ Set.Icc (0 : ℝ) 1, payoff f m p x=y}
    IsLUB cuts M ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, payoff f m p x=M ↔
      x=m ∧ (L=R ∨ L < R ∧ p=0 ∨ R < L ∧ p=1)) ∧
      ∀ d : ℝ, 0 < d → d ≤ m → m + d ≤ 1 → ∃ g : ℝ, 0 < g ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, d ≤ |x - m| → payoff f m p x ≤ M - g := by
  intro L R M cuts
  have mm : m ∈ Set.Icc (0 : ℝ) 1 := ⟨mid.1.le, mid.2.le⟩
  have l : L ≤ M := le_max_left ..; have r : R ≤ M := le_max_right ..
  have below x (hx : x < m) : payoff f m p x=f x - f 0 := by simp [payoff, hx]
  have above x (hx : m < x) : payoff f m p x=f 1 - f x := by simp [payoff, not_lt_of_ge hx.le, hx]
  have tie : payoff f m p m=p * L + (1 - p) * R := by simp [payoff, L, R]
  have atMost x (hx : x ∈ Set.Icc (0 : ℝ) 1) : payoff f m p x ≤ M := by
    rcases lt_trichotomy x m with h | h|h
    · rw [below x h]; change f m - f 0 ≤ M at l; linarith [inc hx mm h]
    · rw [h, tie]; linarith only [mul_nonneg prob.1 (sub_nonneg.mpr l),
        mul_nonneg (sub_nonneg.mpr prob.2) (sub_nonneg.mpr r)]
    · rw [above x h]; change f 1 - f m ≤ M at r; linarith [inc mm hx h]
  refine ⟨⟨by rintro _ ⟨x, hx, rfl⟩; exact atMost x hx, ?_⟩, ?_, ?_⟩
  · intro z ub; apply max_le
    · have closed : IsClosed {x | f x - f 0 ≤ z} :=
        isClosed_le (cont.sub continuous_const) continuous_const
      have near : Set.Ioo 0 m ⊆ {x | f x - f 0 ≤ z} := fun x hx => ub ⟨x,
        ⟨hx.1.le, (hx.2.trans mid.2).le⟩, below x hx.2⟩
      have h := closure_minimal near closed; rw [closure_Ioo mid.1.ne] at h
      exact h ⟨mid.1.le, le_rfl⟩
    · have closed : IsClosed {x | f 1 - f x ≤ z} :=
        isClosed_le (continuous_const.sub cont) continuous_const
      have near : Set.Ioo m 1 ⊆ {x | f 1 - f x ≤ z} := fun x hx => ub ⟨x,
        ⟨(mid.1.trans hx.1).le, hx.2.le⟩, above x hx.1⟩
      have h := closure_minimal near closed; rw [closure_Ioo mid.2.ne] at h
      exact h ⟨le_rfl, mid.2.le⟩
  · intro x hx; rcases lt_trichotomy x m with h | h|h
    · have strict : payoff f m p x < M := by
        rw [below _ h]; apply lt_of_lt_of_le _ l
        dsimp [L]; linarith [inc hx mm h]
      exact iff_of_false strict.ne (fun g => h.ne g.1)
    · subst x; rw [tie]; simp only [true_and]; dsimp [M]
      rcases lt_trichotomy L R with lt|sam|gt
      · rw [max_eq_right lt.le]; constructor
        · intro eq; right; left; refine ⟨lt, ?_⟩; by_contra ne
          nlinarith only [eq, mul_pos (lt_of_le_of_ne prob.1 (Ne.symm ne)) (sub_pos.mpr lt)]
        · rintro (eq|⟨_, zero⟩|⟨bad, _⟩) <;> grind
      · rw [sam]; simp; ring
      · rw [max_eq_left gt.le]; constructor
        · intro eq; right; right; refine ⟨gt, ?_⟩; by_contra ne
          nlinarith only [eq, mul_pos (sub_pos.mpr (lt_of_le_of_ne prob.2 ne)) (sub_pos.mpr gt)]
        · rintro (eq|⟨bad, _⟩|⟨_, one⟩) <;> grind
    · have strict : payoff f m p x < M := by
        rw [above _ h]; apply lt_of_lt_of_le _ r
        dsimp [R]; linarith [inc mm hx h]
      exact iff_of_false strict.ne (fun g => h.ne (g.1.symm))
  · intro d pos low high
    have im : m - d ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [mid.2]⟩
    have ip : m + d ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [mid.1], high⟩
    have lb : f (m - d) - f 0 < M := lt_of_lt_of_le (sub_lt_sub_right (inc im mm (by linarith)) _) l
    have rb : f 1 - f (m + d) < M := lt_of_lt_of_le (sub_lt_sub_left (inc mm ip (by linarith)) _) r
    let k := max (f (m - d) - f 0) (f 1 - f (m + d)); refine ⟨M - k, sub_pos.mpr (max_lt lb rb), ?_⟩
    intro x hx far; rw [sub_sub_cancel]; rcases le_abs.mp far with plus|minus
    · rw [above x (by linarith)]
      exact (sub_le_sub_left (inc.monotoneOn ip hx (by linarith)) _).trans (le_max_right ..)
    · rw [below x (by linarith)]
      exact (sub_le_sub_right (inc.monotoneOn hx im (by linarith)) _).trans (le_max_left ..)

end MathlibExt.GameTheory.CutterTieAttainment

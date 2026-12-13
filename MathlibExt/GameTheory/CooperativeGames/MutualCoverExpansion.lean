/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Insurance retention reverses the effect of admitting another member -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MutualCoverExpansion

/-- **Cost to one member facing private prevention incentives.** There are $n$ *other*
members. A policy retains fraction $r$ of each loss and splits the rest equally among
all members, so the effective own share is $x=r+(1-r)/(n+1)$. Independent unit-variance
shocks enter additively; prevention $z≥0$ lowers the member's own expected loss by $z$
and costs $z^2/2$. The argument $q$ is mean prevention by the others. Ignoring a common
baseline loss, cost is expected burden plus half its variance plus prevention cost.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, concerns unilateral
deviations. The mutual policy, independent risks and prevention criterion are defined here. -/
def burden (n : ℕ) (r z q : ℝ) :=
  let x := r + (1 - r) / (n + 1)
  z ^ 2 / 2 - x * z - (1 - x) * q + (x ^ 2 + (1 - x) ^ 2 / n) / 2

/-- **Expansion hurts under full insurance but helps under optimal partial retention.**
For a mutual with at least two members, private effort is uniquely determined by the
own loss share, regardless of others' prevention. Among all retentions $0≤r≤1$, the
unique least equilibrium cost per member is achieved at $r=n/(2n+1)$, where $n$ counts
others. Admitting one more identical member strictly raises that cost under full pooling
but strictly lowers the cost when each size chooses its best retention. This comparison
accounts both for diversification and the endogenous change in prevention.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares individual
choices. The opposite strict expansion effects and optimal retention are proved here. -/
theorem expand (n : ℕ) (others : 0 < n) :
    let x := fun (m : ℕ) (r : ℝ) => r + (1 - r) / (m + 1)
    let C := fun m r => burden m r (x m r) (x m r)
    let opt := fun m : ℕ => (m : ℝ) / (2 * m + 1)
    (∀ r ∈ Set.Icc (0 : ℝ) 1,∀ q z, (0≤z ∧ ∀ t≥0, burden n r z q≤burden n r t q) ↔ z=x n r) ∧
      (∀ m : ℕ, 0<m → opt m ∈ Set.Ioo 0 1 ∧ ∀ r ∈ Set.Icc (0 : ℝ) 1,
        C m (opt m)≤C m r ∧ (C m (opt m)=C m r ↔ r=opt m)) ∧
      C n 0<C (n + 1) 0 ∧ C (n + 1) (opt (n + 1))<C n (opt n) := by
  intro x C opt
  have best m (mp : 0<m) : C m (opt m)= -(m : ℝ) / (2 * (2 * m + 1)) := by
    dsimp [C, x, burden, opt]; field_simp; ring
  have full m (mp : 0<m) : C m 0= -(m : ℝ) / (2 * ((m : ℝ) + 1) ^ 2) := by
    dsimp [C, x, burden]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r box q z
    have xp : 0≤x n r := add_nonneg box.1 (div_nonneg (sub_nonneg.mpr box.2) (by positivity))
    have gap t : burden n r t q - burden n r (x n r) q=(t - x n r) ^ 2 / 2 := by
      dsimp [burden, x]; ring
    constructor
    · intro h; by_contra ne
      nlinarith only [h.2 _ xp, gap z, sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    · rintro rfl; exact ⟨xp, fun t _ => by nlinarith only [gap t, sq_nonneg (t - x n r)]⟩
  · intro m mp; have mm : (0 : ℝ)<m := by exact_mod_cast mp
    refine ⟨⟨div_pos mm (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩, ?_⟩
    intro r _; have eq : (C m r - C m (opt m)) * (2 * ((m : ℝ) + 1) ^ 2)=
        ((2 * m + 1) * m : ℝ) * (r - opt m) ^ 2 := by
      rw [best _ mp]; dsimp [C, x, burden, opt]; field_simp; ring
    have pr : (0 : ℝ)<(2 * m + 1) * m := by positivity
    have denom : (0 : ℝ)<2 * ((m : ℝ) + 1) ^ 2 := by positivity
    rcases eq_or_ne r (opt m) with h | h
    · rw [h]; simp
    · have inc := mul_pos pr (sq_pos_of_ne_zero (sub_ne_zero.mpr h)); rw [← eq] at inc
      have strict := sub_pos.mp ((mul_pos_iff_of_pos_right denom).1 inc)
      exact ⟨strict.le, iff_of_false strict.ne h⟩
  · rw [full _ others, full _ (by omega)]; push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have one : (1 : ℝ)≤n := by exact_mod_cast others
    nlinarith only [one, sq_pos_of_pos (show 0<(n : ℝ) by positivity)]
  · rw [best _ (by omega), best _ others]; push_cast
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith

end MathlibExt.GameTheory.MutualCoverExpansion

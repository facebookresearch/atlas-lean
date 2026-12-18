/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! # Persistent jobs and public hiring and separation costs -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.JobAdjustmentBand
open Finset

/-- **Stationary one-period optimization with two inherited job states.** Each period has
a fresh public productivity draw $z_i$ with probability $p_i$. Operating earns $z_i$;
changing an idle job into an active one costs $h≥0$ and closing an active job costs $f≥0$.
An idle and an active job have ex ante values $u,v$ before the draw. The selected state
becomes the next period's inherited state. Both actions are allowed on weak payoff ties.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, discounts continuation payoffs.
The two-state employment and adjustment-cost equations are defined here. -/
def consistent {I : Type*} [Fintype I] (p z : I → ℝ) (d h f u v : ℝ) :=
  u=∑ i, p i * max (d * u) (z i - h + d * v) ∧ v=∑ i, p i * max (d * u - f) (z i + d * v)

/-- **Hysteresis from hiring and separation costs.** Under $0<d<1$, nonnegative fees
and nonnegative masses on finitely many draws totalling one, let $q$ solve
$q=E[\min(h,\max(-f,z+dq))]$. This equation has a unique real solution in $[-f,h]$;
there are no others outside. The idle value is $E[\max(0,z+dq-h)]/(1-d)$ and the active
value exceeds it by $q$ (a signed difference). Hiring beats or ties remaining idle exactly
when $z≥h-dq$; keeping an existing job beats or ties separation exactly when $z≥-f-dq$.
The two thresholds differ by $h+f$ irrespective of the distribution of productivity.
The equations determine both values uniquely, also when a draw has zero probability.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, §6.4.1, p. 130, uses discounted payoffs.
The common value difference and state-dependent work thresholds are proved here. -/
theorem thresholds {I : Type*} [Fintype I] (p z : I → ℝ) (nn : ∀ i, 0 ≤ p i)
    (mass : ∑ i, p i = 1) (d h f : ℝ) (disc : d ∈ Set.Ioo 0 1) (hire : 0 ≤ h) (fire : 0 ≤ f) :
    let clip := fun y : ℝ => min h (max (-f) y)
    let M := fun q : ℝ => ∑ i, p i * clip (z i + d * q)
    let A := fun q : ℝ => ∑ i, p i * max 0 (z i + d * q - h)
    ∃ q, q ∈ Set.Icc (-f) h ∧ (∀ x : ℝ, x=M x ↔ x=q) ∧
      let u := A q / (1 - d); let v := u + q
      (∀ a b : ℝ, consistent p z d h f a b ↔ a=u ∧ b=v) ∧
      ∀ s : ℝ, (d * u ≤ s - h + d * v ↔ h - d * q ≤ s) ∧
        (d * u - f ≤ s + d * v ↔ -f - d * q ≤ s) := by
  classical
  intro clip M A
  have span : -f ≤ h := by linarith
  have const (c : ℝ) : (∑ i, p i * c)=c := by rw [← sum_mul, mass, one_mul]
  have bound x : M x ∈ Set.Icc (-f) h := by
    constructor
    · rw [← const (-f)]; apply sum_le_sum; intro i _
      exact mul_le_mul_of_nonneg_left (le_min span (le_max_left ..)) (nn i)
    · rw [← const h]; apply sum_le_sum; intro i _
      exact mul_le_mul_of_nonneg_left (min_le_left ..) (nn i)
  have mono : StrictMono (fun x : ℝ => x - M x) := by
    intro x y xy
    have limit i : clip (z i + d * y) - clip (z i + d * x) ≤ d * (y - x) := by
      dsimp [clip]; have inc := mul_nonneg disc.1.le (sub_nonneg.mpr xy.le); grind
    have sum := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (limit i) (nn i))
    simp_rw [mul_sub] at sum; rw [sum_sub_distrib] at sum
    change M y - M x ≤ _ at sum; have rhs := const (d * (y - x))
    simp_rw [mul_sub] at rhs
    linarith only [sum, rhs, mul_pos (sub_pos.mpr disc.2) (sub_pos.mpr xy)]
  have con : Continuous (fun x : ℝ => x - M x) := by dsimp [M, clip]; fun_prop
  obtain ⟨q, inQ, eq⟩ := intermediate_value_Icc span con.continuousOn
    (show 0 ∈ Set.Icc (-f - M (-f)) (h - M h) from
      ⟨sub_nonpos.mpr (bound _).1, sub_nonneg.mpr (bound _).2⟩)
  change q - M q=0 at eq
  have unique x : x=M x ↔ x=q := by
    constructor
    · intro v; apply mono.injective; change x - M x=q - M q; rw [eq]; exact sub_eq_zero.mpr v
    · rintro rfl; linarith only [eq]
  have form a b : consistent p z d h f a b ↔ a=d * a + A (b - a) ∧ b - a=M (b - a) := by
    let q := b - a
    have idle i : max (d * a) (z i - h + d * b)=d * a + max 0 (z i + d * q - h) := by
      dsimp [q]; grind
    have diff i :
        max (d * a - f) (z i + d * b)=max (d * a) (z i - h + d * b) + clip (z i + d * q) := by
      dsimp [clip, q]; grind
    dsimp only [consistent]; simp_rw [diff, idle, mul_add, sum_add_distrib, const]
    change (a=d * a + A q ∧ b=d * a + A q + M q) ↔ _
    constructor <;> rintro ⟨x, y⟩ <;> exact ⟨x, by linarith only [x, y]⟩
  refine ⟨q, inQ, unique, ?_⟩; intro u v; constructor
  · intro a b; rw [form, unique]; have den := sub_pos.mpr disc.2
    constructor
    · rintro ⟨x, y⟩; rw [y] at x; have av : a=u := (eq_div_iff den.ne').2 (by linarith only [x])
      exact ⟨av, by dsimp [v]; linarith only [av, y]⟩
    · rintro ⟨rfl, rfl⟩; have gap : v - u=q := by dsimp [v]; ring
      have z := div_mul_cancel₀ (A q) den.ne'; change u * (1 - d)=_ at z
      rw [gap]; exact ⟨by linarith only [z], rfl⟩
  · intro s; dsimp [v]; constructor <;> constructor <;> intro l <;> linarith only [l]

end MathlibExt.GameTheory.JobAdjustmentBand

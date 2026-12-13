/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Matching rights and compensation for an outside quote -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.MatchingOptionBreakFee

/-- **Expected gain from an outside offer subject to a right to match.** An outside
user values the asset at $v$ and offers $b$ in the unit interval before the incumbent's
public use value is drawn uniformly there. The incumbent takes the asset at $b$ if
that value exceeds the offer. In that event the outside user receives the fraction
$k$ of its own quote; otherwise it acquires the asset and pays $b$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares alternative
actions. The matching rule and fee are specific to this market. -/
def gain (k v b : ℝ) := b * (v - b) + (1 - b) * k * b

/-- **Dispersion across assignment opportunities determines the best matching compensation.**
An outside value is publicly either $1/2-u$ or $1/2+u$, equally often, with
$0≤u≤1/2$. Quotes are optimized separately before the incumbent draw. For a fee
fraction between zero and one use the coordinate $s=k/(1+k)$, between zero and
one half. The unique best quote for each value $v$ is $(v+(1-v)s)/2$. Expected
surplus lost to inefficient matching, relative to assigning to the higher user,
is minimized by the largest fee precisely when $12u²≤1$. Beyond this threshold
the unique optimal coordinate is $(1-4u²)/(1+4u²)$; at maximal dispersion the
best fee is zero. All quotes and both optimization domains include their endpoints.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, compares available
choices. The efficiency criterion and the optimal fee are derived here. -/
theorem efficient (u : ℝ) (hu : u ∈ Set.Icc 0 (1 / 2)) :
    let I := Set.Icc (0 : ℝ) (1 / 2); let V := Set.Icc (0 : ℝ) 1
    let K := fun s : ℝ => s / (1 - s); let b := fun s v : ℝ => (v + (1 - v) * s) / 2
    let loss := fun s : ℝ =>
      ((1 / 2 - u - b s (1 / 2 - u)) ^ 2 + (1 / 2 + u - b s (1 / 2 + u)) ^ 2) / 4
    let root := (1 - 4 * u ^ 2) / (1 + 4 * u ^ 2); let T := min (1 / 2) root
    (∀ k ∈ V, ∃! s : ℝ, s ∈ I ∧ K s=k) ∧
      (∀ s ∈ I,∀ v ∈ V, b s v ∈ V ∧ ∀ x ∈ V,
        gain (K s) v x≤gain (K s) v (b s v) ∧ (gain (K s) v x=gain (K s) v (b s v) ↔ x=b s v)) ∧
      T ∈ I ∧ (∀ s ∈ I, loss T≤loss s ∧ (loss T=loss s ↔ s=T)) ∧
      (T=1 / 2 ↔ 12 * u ^ 2≤1) ∧ (T=0 ↔ u=1 / 2) := by
  intro I V K b loss root T
  have ds : 0<1 + 4 * u ^ 2 := by positivity
  have eq : root * (1 + 4 * u ^ 2)=1 - 4 * u ^ 2 := div_mul_cancel₀ _ ds.ne'
  have upper := hu.2; have lower := hu.1
  have rr : 0≤root := by
    apply div_nonneg _ ds.le; nlinarith only [mul_nonneg (sub_nonneg.mpr upper)
      (show 0≤1 / 2 + u by linarith)]
  have feasible : T ∈ I := ⟨le_min (by norm_num) rr, min_le_left ..⟩
  refine ⟨?_, ?_, feasible, ?_, ?_, ?_⟩
  · intro k hk; have dk : 0<1 + k := by linarith [hk.1]
    let s := k / (1 + k); have atS : s * (1 + k)=k := div_mul_cancel₀ _ dk.ne'
    have sl : 0≤s := div_nonneg hk.1 dk.le
    have su : s≤1 / 2 := (div_le_iff₀ dk).2 (by linarith [hk.2])
    refine ⟨s,⟨⟨sl, su⟩, (div_eq_iff (by linarith : 1 - s≠0)).2 (by linarith only [atS])⟩, ?_⟩
    rintro z ⟨hz, e⟩; have zq := (div_eq_iff (by linarith [hz.2] : 1 - z≠0)).1 e
    exact (eq_div_iff dk.ne').2 (by nlinarith only [zq])
  · intro s hs v hv; have pos : 0<1 - s := by linarith [hs.2]
    have kd : K s * (1 - s)=s := div_mul_cancel₀ _ pos.ne'
    have kn : 0≤K s := div_nonneg hs.1 pos.le
    have qn : 0≤b s v := by dsimp [b]; nlinarith [hv.1, mul_nonneg (sub_nonneg.mpr hv.2) hs.1]
    have qu : b s v≤1 := by dsimp [b]; nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) pos.le, hv.2]
    refine ⟨⟨qn, qu⟩, ?_⟩; intro x _
    have stat : 2 * (1 + K s) * b s v=v + K s := by
      dsimp [b]; nlinarith only [kd, congrArg (v*·) kd]
    have gap : gain (K s) v (b s v) - gain (K s) v x=(1 + K s) * (x - b s v) ^ 2 := by
      dsimp [gain]; nlinarith only [congrArg ((x - b s v)*·) stat]
    have cp : 0<1 + K s := by linarith
    refine ⟨by nlinarith only [gap, mul_nonneg cp.le (sq_nonneg (x - b s v))], ?_, ?_⟩
    · intro e; by_contra ne
      nlinarith only [e, gap, mul_pos cp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro rfl; rfl
  · intro s hs
    have slope : 0≤(s - T) * ((1 + 4 * u ^ 2) * T - (1 - 4 * u ^ 2)) := by
      rcases le_total (1 / 2) root with h | h
      · dsimp [T]; rw [min_eq_left h]; apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hs.2)
        nlinarith only [eq, mul_le_mul_of_nonneg_right h ds.le]
      · dsimp [T]; rw [min_eq_right h]; rw [mul_comm _ root, eq]; simp
    have gap : 32 * (loss s - loss T)=
        (1 + 4 * u ^ 2) * (s - T) ^ 2 + 2 * (s - T) * ((1 + 4 * u ^ 2) * T - (1 - 4 * u ^ 2)) := by
      dsimp [loss, b]; ring
    refine ⟨by nlinarith only [gap, slope, mul_nonneg ds.le (sq_nonneg (s - T))], ?_, ?_⟩
    · intro h; by_contra ne
      nlinarith only [gap, h, slope, mul_pos ds (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))]
    · rintro rfl; rfl
  · change min _ _=_ ↔ _; rw [min_eq_left_iff]; dsimp only [root]; rw [le_div_iff₀ ds]
    constructor <;> intro h <;> linarith
  · dsimp only [T]; rcases le_total (1 / 2) root with h | h
    · rw [min_eq_left h]; constructor
      · norm_num
      · intro e; subst u; norm_num [root] at h
    · rw [min_eq_right h]; constructor
      · intro e; rw [e] at eq; by_contra ne
        have lt := lt_of_le_of_ne upper ne
        nlinarith only [eq, mul_pos (show 0<1 / 2 + u by linarith) (sub_pos.mpr lt)]
      · intro e; subst u; norm_num [root]

end MathlibExt.GameTheory.MatchingOptionBreakFee

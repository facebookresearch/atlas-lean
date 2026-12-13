/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-! # When extra pay for a pair of entrants eliminates interior mixing -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.CrowdedLaunchPrize

/-- **Entry advantage after adding a payment only for a two-entrant outcome.**
With three players and independent common entry probability $x$ among the other
two, take the baseline gain from entering over abstaining to be the product of
$x-u^2(1-x)$ and $x-v^2(1-x)$. This normalization and the baseline incentives are
inputs; no baseline prize implementation is required. If exactly one rival enters,
the entrant receives an additional $d/2$. No other outcome is changed, so the
increment in expected gain is $dx(1-x)$. Positive odds $z$ mean $x=z/(1+z)$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, compares mixed
payoffs. The baseline gain and pair-only payment are specified here. -/
def gain (u v d x : ℝ) := (x - u ^ 2 * (1 - x)) * (x - v ^ 2 * (1 - x)) + d * x * (1 - x)

/-- **A pair bonus merges the two interior participation equilibria at geometric-mean odds.**
Let $0<u<v$ and let $d≥0$ be twice the extra payment per entrant when exactly two
enter. Interior symmetric equilibria are the positive odds at which entry and
abstention have equal return. Below $d=(v-u)^2$ there are exactly two such odds,
straddling $uv$ and multiplying to $(uv)^2$. At the threshold only $uv$ remains;
above it there is no interior equilibrium and entry is strictly better throughout.
The two odds are the half-sum and half-difference of $u^2+v^2-d$ and the square root
of its square less $4(uv)^2$. The claim concerns interior mixing, not pure play.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, gives the payoff
comparison. The collision of entry rates under the pair bonus is derived here. -/
theorem collision (u v d : ℝ) (odds : 0 < u ∧ u < v) (bonus : 0 ≤ d) :
    let K := (v - u) ^ 2; let m := u * v; let s := u ^ 2 + v ^ 2 - d
    let h := Real.sqrt (s ^ 2 - 4 * m ^ 2); let l := (s - h) / 2; let r := (s + h) / 2
    let value := fun z => gain u v d (z / (1 + z))
    (d<K → 0<l ∧ l<m ∧ m<r ∧ l * r=m ^ 2 ∧ ∀ z>0, value z=0 ↔ z=l ∨ z=r) ∧
      (d=K → ∀ z>0, value z=0 ↔ z=m) ∧ (K<d → ∀ z>0, 0<value z) ∧
        (d<K → ∀ z>0, value z<0 ↔ l<z ∧ z<r) ∧
          (d≠0 ∧ d<K → u ^ 2<l ∧ r<v ^ 2) := by
  intro K m s h l r value; have up := odds.1; have vp := up.trans odds.2
  have mp : 0<m := mul_pos up vp
  have diff : s - 2 * m=K - d := by dsimp [s, m, K]; ring
  have form z (zp : 0<z) : value z * (1 + z) ^ 2=z ^ 2 - s * z + m ^ 2 := by
    dsimp [value, gain, s, m]; field_simp [(by linarith : 0<1 + z).ne']; ring
  have shift z : z ^ 2 - s * z + m ^ 2=(z - m) ^ 2 + (d - K) * z := by
    nlinarith only [congrArg (fun t : ℝ => t * z) diff]
  have roots (small : d<K) : 0<l ∧ l<m ∧ m<r ∧ l * r=m ^ 2 ∧ l + r=s := by
    have sp : 0<s - 2 * m := by linarith only [diff, small]
    have rad : 0<s ^ 2 - 4 * m ^ 2 := by nlinarith only [mul_pos sp (show 0<s + 2 * m by linarith)]
    have eq : h ^ 2=s ^ 2 - 4 * m ^ 2 := Real.sq_sqrt rad.le
    have hp : 0<h := Real.sqrt_pos.2 rad
    have pos : h<s := by
      by_contra no; nlinarith only [eq, sq_pos_of_pos mp,
        mul_nonneg (sub_nonneg.mpr (not_lt.mp no)) (show 0≤h + s by linarith)]
    have cross : s - 2 * m<h := by
      by_contra no; nlinarith only [eq, mul_pos mp sp,
        mul_nonneg (sub_nonneg.mpr (not_lt.mp no)) (show 0≤s - 2 * m + h by linarith)]
    dsimp [l, r]; exact ⟨by linarith, by linarith, by linarith, by nlinarith only [eq], by ring⟩
  have factors z (small : d<K) : z ^ 2 - s * z + m ^ 2=(z - l) * (z - r) := by
    obtain ⟨_, _, _, prod, sum⟩ := roots small
    nlinarith only [prod, congrArg (fun y : ℝ => y * z) sum]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro small; obtain ⟨lp, lm, mr, prod, _⟩ := roots small
    refine ⟨lp, lm, mr, prod, ?_⟩; intro z zp; have eq := form z zp; rw [factors _ small] at eq
    constructor
    · intro zero; rw [zero, zero_mul] at eq; simpa only [mul_eq_zero, sub_eq_zero] using eq.symm
    · rintro (one|two) <;> rw [show (z - l) * (z - r)=0 by
        first | rw [one]; ring | rw [two]; ring] at eq
      all_goals exact (mul_eq_zero.mp eq).resolve_right (by positivity)
  · intro tie z zp; have eq := form z zp; rw [shift, tie, sub_self, zero_mul, add_zero] at eq
    constructor
    · intro zero; rw [zero, zero_mul] at eq; nlinarith only [eq, sq_nonneg (z - m)]
    · intro same; rw [same, sub_self] at eq; rw [same]
      exact (mul_eq_zero.mp (by simpa using eq)).resolve_right (by positivity : (1 + m) ^ 2≠0)
  · intro high z zp; have eq := form z zp; rw [shift] at eq
    exact pos_of_mul_pos_left (by
      linarith only [eq, sq_nonneg (z - m), mul_pos (sub_pos.mpr high) zp]) (sq_nonneg (1 + z))
  · intro small z zp; have eq := form z zp; rw [factors _ small] at eq
    have ord := (roots small).2.1.trans (roots small).2.2.1
    have test : value z<0 ↔ value z * (1 + z) ^ 2<0 := by
      constructor
      · intro h; exact mul_neg_of_neg_of_pos h (by positivity)
      · intro h; exact neg_of_mul_neg_left h (sq_nonneg _)
    rw [test, eq, mul_neg_iff]; constructor
    · rintro (⟨a, b⟩|⟨a, b⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨a, b⟩; exact Or.inl ⟨sub_pos.mpr a, sub_neg.mpr b⟩
  · rintro ⟨dn, small⟩; have dp := lt_of_le_of_ne bonus (Ne.symm dn)
    have lm := (roots small).2.1; have mr := (roots small).2.2.1
    have uv2 : u ^ 2<m := by dsimp [m]; nlinarith only [mul_pos up (sub_pos.mpr odds.2)]
    have mv2 : m<v ^ 2 := by dsimp [m]; nlinarith only [mul_pos vp (sub_pos.mpr odds.2)]
    have lo := factors (u ^ 2) small; have hi := factors (v ^ 2) small
    dsimp [s, m] at lo hi
    constructor
    · by_contra no; nlinarith only [lo, mul_pos dp (sq_pos_of_pos up),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (not_lt.mp no))
          (show u ^ 2 - r≤0 by linarith)]
    · by_contra no; nlinarith only [hi, mul_pos dp (sq_pos_of_pos vp),
        mul_nonpos_of_nonneg_of_nonpos (show 0≤v ^ 2 - l by linarith)
          (sub_nonpos.mpr (not_lt.mp no))]

end MathlibExt.GameTheory.CrowdedLaunchPrize

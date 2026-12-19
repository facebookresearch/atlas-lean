/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.UnrootedBinaryTreeCount
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeathTransition
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Joint identifiability in the TKF91 model without an immortal link

In the binary model of Xue, Legried and Fan, every insertion has an ordinary site as its
parent. Consequently the length law from `M` initial sites is the existing `transitionProb`
for `M` independent linear birth–death families, not a process with immigration.

We recover both time-scaled indel rates and `M` from the actual first three raw moments of
this kernel. The positive square root in the inverse recovers the growth factor on both
sides of criticality. At criticality only the first two moments are needed.
-/

@[expose] public section

namespace TKF91

open MathlibExt.Probability.LinearBirthDeath Real

noncomputable section

/-- For a length mass function `p` on `ℕ`, the triple of raw moments of orders one, two and
three, each computed as `∑ nᵏ p(n)`. The sums are totalized; all three converge for the
nonnegative rates and times of the linear birth–death transition law.

Domain: any real-valued mass function on the natural numbers.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Theorem 2. -/
def lengthMoments (p : ℕ → ℝ) : ℝ × ℝ × ℝ :=
  (∑' n : ℕ, (n : ℝ) * p n, ∑' n : ℕ, (n : ℝ) ^ 2 * p n, ∑' n : ℕ, (n : ℝ) ^ 3 * p n)

/-- Decode a moment triple `(a,s,c)` to `(M,μt,λt)`. The normalized second and third
factorial cumulants are `u = (s-a-a²)/a` and `v = (c-3s+2a-3a(s-a)+2a³)/a`. Put
`B = √(2v-3u²)` and `H = (u+B)/2`. Return `M = a/B`, `λt = H log(B)/(B-1)` and
`μt = λt-log(B)`, using `λt = H` when `B = 1`. This total function is an inverse on the
moment triples of nonempty initial sequences, not on arbitrary triples of reals.

Domain: any real triple; the inverse theorem assumes a nonempty root and nonnegative rates and time.

Sources: derived here from Xue, Legried and Fan, arXiv:2410.09620v2, §4.1, equations (5),
(6), (11); the square-root form eliminates the rate ratio. -/
def decodeLength (moments : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let (a, s, c) := moments
  let u := (s - a - a ^ 2) / a
  let v := (c - 3 * s + 2 * a - 3 * a * (s - a) + 2 * a ^ 3) / a
  let B := √(2 * v - 3 * u ^ 2)
  let H := (u + B) / 2
  let birth := if B = 1 then H else H * log B / (B - 1)
  (a / B, birth - log B, birth)

private def tailOdds (b d t : ℝ) : ℝ := geomRatio b d t / (1 - geomRatio b d t)

private lemma survival_identity {b d t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) :
    1 - extinctionProb b d t = exp ((b - d) * t) * (1 - geomRatio b d t) := by
  by_cases h : b = d
  · subst d
    simp [extinctionProb, geomRatio]
  · rw [one_sub_extinctionProb_of_ne hb ht h, one_sub_geomRatio_of_ne hb ht h]
    ring

private lemma odds_mul_diff {b d t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) (h : b ≠ d) :
    tailOdds b d t * (b - d) = b * (exp ((b - d) * t) - 1) := by
  rw [tailOdds, one_sub_geomRatio_of_ne hb ht h]
  simp only [geomRatio, ite_eq_right h]
  field_simp [denom_ne_zero hb ht h, sub_ne_zero.mpr h]

private lemma balanced_odds {b t : ℝ} (hb : 0 ≤ b) (ht : 0 ≤ t) : tailOdds b b t = b * t := by
  have hn : 1 + b * t ≠ 0 := by positivity
  simp only [tailOdds, geomRatio, ↓reduceIte]
  rw [one_sub_div hn, show 1 + b * t - b * t = 1 by ring, one_div, div_inv_eq_mul,
    div_mul_cancel₀ _ hn]

private def m₂ (m B H : ℝ) := m * B * (1 + 2 * H) + m * (m - 1) * B ^ 2

private def m₃ (m B H : ℝ) := m * B * (1 + 6 * H + 6 * H ^ 2) +
  3 * m * (m - 1) * B ^ 2 * (1 + 2 * H) + m * (m - 1) * (m - 2) * B ^ 3

private lemma founder_moments {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) :
    let B := exp ((b - d) * t)
    let H := tailOdds b d t
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * prob b d t n) (B * (1 + 2 * H)) ∧
    HasSum (fun n : ℕ => (n : ℝ) ^ 3 * prob b d t n) (B * (1 + 6 * H + 6 * H ^ 2)) := by
  let B := exp ((b - d) * t)
  let q := geomRatio b d t
  have hB : 0 < B := exp_pos _
  have hs : 1 - extinctionProb b d t = B * (1 - q) := survival_identity hb ht
  have hq : 0 < 1 - q := by
    have h := one_sub_extinctionProb_pos hb hd ht
    rw [hs] at h
    exact pos_of_mul_pos_right h hB.le
  have h0 : 0 ≤ q := by
    have h := prob_nonneg hb hd ht 2
    change 0 ≤ (1 - extinctionProb b d t) * (1 - q) * q ^ 1 at h
    rw [pow_one] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos (one_sub_extinctionProb_pos hb hd ht) hq)
  have hnorm : ‖q‖ < 1 := by rw [Real.norm_of_nonneg h0]; linarith
  have s₀ := hasSum_geometric_of_norm_lt_one hnorm
  have s₁ := hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have s₂ := hasSum_sq_mul_geometric_of_norm_lt_one hnorm
  have s₃ := hasSum_pow_mul_geometric_of_norm_lt_one 3 hnorm
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond, Nat.factorial] at s₃
  constructor
  · apply (hasSum_nat_add_iff' 1).mp
    convert ((s₂.add (s₁.mul_left 2)).add s₀).mul_left (B * (1 - q) ^ 2) using 1
    · funext n
      simp only [Nat.cast_add, Nat.cast_one, prob, hs, show geomRatio b d t = q from rfl]
      ring
    · simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul,
        sub_zero]
      change B * (1 + 2 * (q / (1 - q))) = _
      field_simp [hq.ne']
      ring
  · apply (hasSum_nat_add_iff' 1).mp
    convert (((s₃.add (s₂.mul_left 3)).add (s₁.mul_left 3)).add s₀).mul_left
      (B * (1 - q) ^ 2) using 1
    · funext n
      simp only [Nat.cast_add, Nat.cast_one, prob, hs, show geomRatio b d t = q from rfl]
      ring
    · simp only [Finset.sum_range_one, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), zero_mul,
        sub_zero]
      change B * (1 + 6 * (q / (1 - q)) + 6 * (q / (1 - q)) ^ 2) = _
      field_simp [hq.ne']
      ring

private lemma cross {f g : ℕ → ℝ} {a c : ℝ} (hf : HasSum f a) (hg : HasSum g c)
    (hf₀ : ∀ n, 0 ≤ f n) (hg₀ : ∀ n, 0 ≤ g n) :
    HasSum (fun n => ∑ p ∈ Finset.antidiagonal n, f p.1 * g p.2) (a * c) := by
  have hp := hf.summable.mul_of_nonneg hg.summable hf₀ hg₀
  rw [← hf.tsum_eq, ← hg.tsum_eq, hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable hp]
  exact (summable_sum_mul_antidiagonal_of_summable_mul hp).hasSum

private lemma transition_moments {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t) (M : ℕ) :
    let p := transitionProb b d t M
    let B := exp ((b - d) * t)
    let H := tailOdds b d t
    HasSum (fun n : ℕ => (n : ℝ) ^ 2 * p n) (m₂ M B H) ∧
    HasSum (fun n : ℕ => (n : ℝ) ^ 3 * p n) (m₃ M B H) := by
  obtain ⟨f₂, f₃⟩ := founder_moments hb hd ht
  have f₀ := hasSum_prob hb hd ht
  have f₁ := hasSum_mul_prob hb hd ht
  have nn := prob_nonneg hb hd ht
  induction M with
  | zero =>
    constructor <;> convert (hasSum_zero (α := ℝ) (β := ℕ)) using 1 <;>
      first | (funext n; simp [transitionProb, mul_ite]) | simp [m₂, m₃]
  | succ M ih =>
    obtain ⟨p₂, p₃⟩ := ih
    have p₀ := hasSum_transitionProb hb hd ht M
    have p₁ := hasSum_mul_transitionProb hb hd ht M
    have nn' := transitionProb_nonneg hb hd ht M
    have c₂₀ := cross f₂ p₀ (fun n => mul_nonneg (sq_nonneg _) (nn n)) nn'
    have c₁₁ := cross f₁ p₁ (fun n => mul_nonneg n.cast_nonneg (nn n))
      (fun n => mul_nonneg n.cast_nonneg (nn' n))
    have c₀₂ := cross f₀ p₂ nn (fun n => mul_nonneg (sq_nonneg _) (nn' n))
    have c₃₀ := cross f₃ p₀ (fun n => mul_nonneg (by positivity) (nn n)) nn'
    have c₂₁ := cross f₂ p₁ (fun n => mul_nonneg (sq_nonneg _) (nn n))
      (fun n => mul_nonneg n.cast_nonneg (nn' n))
    have c₁₂ := cross f₁ p₂ (fun n => mul_nonneg n.cast_nonneg (nn n))
      (fun n => mul_nonneg (sq_nonneg _) (nn' n))
    have c₀₃ := cross f₀ p₃ nn (fun n => mul_nonneg (by positivity) (nn' n))
    constructor
    · convert (c₂₀.add (c₁₁.mul_left 2)).add c₀₂ using 1
      · funext n
        simp only [transitionProb, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ij hij
        rw [← Finset.mem_antidiagonal.mp hij]
        push_cast
        ring
      · simp only [m₂, Nat.cast_succ]; ring
    · convert ((c₃₀.add (c₂₁.mul_left 3)).add (c₁₂.mul_left 3)).add c₀₃ using 1
      · funext n
        simp only [transitionProb, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro ij hij
        rw [← Finset.mem_antidiagonal.mp hij]
        push_cast
        ring
      · simp only [m₂, m₃, Nat.cast_succ]; ring

private lemma decode_moments {m B H : ℝ} (hm : m ≠ 0) (hB : 0 < B) :
    decodeLength (m * B, m₂ m B H, m₃ m B H) =
      let b := if B = 1 then H else H * log B / (B - 1)
      (m, b - log B, b) := by
  have h₂ : (m₂ m B H - m * B - (m * B) ^ 2) / (m * B) = 2 * H - B := by
    rw [div_eq_iff (mul_ne_zero hm hB.ne')]; unfold m₂; ring
  have h₃ : (m₃ m B H - 3 * m₂ m B H + 2 * (m * B) - 3 * (m * B) * (m₂ m B H - m * B) +
      2 * (m * B) ^ 3) / (m * B) = 6 * H ^ 2 - 6 * H * B + 2 * B ^ 2 := by
    rw [div_eq_iff (mul_ne_zero hm hB.ne')]; unfold m₂ m₃; ring
  simp only [decodeLength, h₂, h₃,
    show 2 * (6 * H ^ 2 - 6 * H * B + 2 * B ^ 2) - 3 * (2 * H - B) ^ 2 = B ^ 2 by ring,
    Real.sqrt_sq hB.le, show (2 * H - B + B) / 2 = H by ring, mul_div_cancel_right₀ m hB.ne']

/-- **Single-leaf indel identifiability.** For insertion and deletion rates `b,d ≥ 0`,
elapsed time `t ≥ 0` and a nonzero initial length `M`, the parameter-free decoder of the
first three raw length moments returns exactly `(M,d*t,b*t)`. This gives a left inverse on
the scaled parameters, not on the unscaled triple `(b,d,t)`. The proof also covers balanced
rates and time zero; at initial length zero every length law is the point mass at zero.

Hypotheses: `0 ≤ b`, `0 ≤ d`, `0 ≤ t` and `M ≠ 0`.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Theorem 2 and Proposition 1 (unequal
positive rates); the endpoint and balanced extensions are derived here from Kendall's law. -/
theorem decodeLength_lengthMoments {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t)
    {M : ℕ} (hM : M ≠ 0) :
    decodeLength (lengthMoments (transitionProb b d t M)) = ((M : ℝ), d * t, b * t) := by
  obtain ⟨s₂, s₃⟩ := transition_moments hb hd ht M
  rw [lengthMoments, (hasSum_mul_transitionProb hb hd ht M).tsum_eq, s₂.tsum_eq, s₃.tsum_eq,
    decode_moments (m := (M : ℝ)) (by exact_mod_cast hM) (exp_pos _)]
  simp only [log_exp]
  by_cases h : b = d
  · subst d
    simp [balanced_odds hb ht]
  · by_cases htime : t = 0
    · subst t
      simp [tailOdds, geomRatio, h]
    · have hB : exp ((b - d) * t) ≠ 1 := by
        simpa only [ne_eq, exp_eq_one_iff] using mul_ne_zero (sub_ne_zero.mpr h) htime
      have he : tailOdds b d t * ((b - d) * t) / (exp ((b - d) * t) - 1) = b * t := by
        rw [div_eq_iff (sub_ne_zero.mpr hB), ← mul_assoc, odds_mul_diff hb ht h]; ring
      simp only [ite_eq_right hB, he, show b * t - (b - d) * t = d * t by ring]

/-- **Critical length law.** For common insertion and deletion rate `d ≥ 0`, time `t ≥ 0`
and `M > 0` ordinary initial sites, the first two raw moments `a,s` obey `a=M`,
`s=M²+2Mdt`, and hence `(s-a²)/(2a)=dt`. No immortal site contributes immigration.

Hypotheses: `0 ≤ d`, `0 ≤ t`, `M ≠ 0`, and the two rates both equal `d`.

Sources: derived here from Xue, Legried and Fan, arXiv:2410.09620v2, Definition 1 and the
second-moment differential equation in §4.4; this is the critical linear birth–death case. -/
theorem balanced_lengthMoments {d t : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) {M : ℕ} (hM : M ≠ 0) :
    let y := lengthMoments (transitionProb d d t M)
    y.1 = M ∧ y.2.1 = (M : ℝ) ^ 2 + 2 * M * d * t ∧
      (y.2.1 - y.1 ^ 2) / (2 * y.1) = d * t := by
  simp only [lengthMoments, (hasSum_mul_transitionProb hd hd ht M).tsum_eq,
    (transition_moments hd hd ht M).1.tsum_eq, balanced_odds hd ht, sub_self, zero_mul,
    exp_zero, mul_one, m₂, true_and]
  constructor
  · ring
  · field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast hM]
    ring

/-- The joint mass at a pair of leaves, with shared stem of duration `w` and pendant paths
of durations `u,v`: mix the product of their conditionally independent length laws over the
stem length `k` with weights `P(M → k,w)`. This describes the model when `b,d,w,u,v ≥ 0`.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, equation (25). -/
def pairLengthProb (b d w u v : ℝ) (M : ℕ) (ij : ℕ × ℕ) : ℝ :=
  ∑' k, transitionProb b d w M k * (transitionProb b d u k ij.1 * transitionProb b d v k ij.2)

/-- Covariance of the two counts for a joint mass function `p` with finite second moments:
`E[ij]-E[i]E[j]`, using both marginals of the same joint law.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, equation (26). -/
def lengthCovariance (p : ℕ × ℕ → ℝ) : ℝ :=
  (∑' ij, (ij.1 : ℝ) * (ij.2 : ℝ) * p ij) -
    (∑' ij, (ij.1 : ℝ) * p ij) * (∑' ij, (ij.2 : ℝ) * p ij)

private lemma mixedMoment {b d w u v : ℝ} {M : ℕ} {f g A C : ℕ → ℝ} {m : ℝ}
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ j, 0 ≤ g j)
    (hA : ∀ k, HasSum (fun i => f i * transitionProb b d u k i) (A k))
    (hC : ∀ k, HasSum (fun j => g j * transitionProb b d v k j) (C k))
    (hm : HasSum (fun k => transitionProb b d w M k * (A k * C k)) m) :
    HasSum (fun ij : ℕ × ℕ => f ij.1 * g ij.2 * pairLengthProb b d w u v M ij) m := by
  let F (k : ℕ) (ij : ℕ × ℕ) := transitionProb b d w M k *
    ((f ij.1 * transitionProb b d u k ij.1) * (g ij.2 * transitionProb b d v k ij.2))
  have row (k : ℕ) : HasSum (F k) (transitionProb b d w M k * (A k * C k)) := by
    exact ((hA k).mul (hC k) ((hA k).summable.mul_of_nonneg (hC k).summable
      (fun i => mul_nonneg (hf i) (transitionProb_nonneg hb hd hu k i))
      (fun j => mul_nonneg (hg j) (transitionProb_nonneg hb hd hv k j)))).mul_left _
  have htot : HasSum (fun k => ∑' ij, F k ij) m := by simpa only [(row _).tsum_eq] using hm
  have hs : Summable (Function.uncurry F) := by
    apply (summable_prod_of_nonneg ?_).2 ⟨fun k => (row k).summable, htot.summable⟩
    rintro ⟨k, i, j⟩
    exact mul_nonneg (transitionProb_nonneg hb hd hw M k) (mul_nonneg
      (mul_nonneg (hf i) (transitionProb_nonneg hb hd hu k i))
      (mul_nonneg (hg j) (transitionProb_nonneg hb hd hv k j)))
  have hswap : HasSum (fun ij => ∑' k, F k ij) m :=
    hs.prod_symm.prod.hasSum_iff.mpr (hs.tsum_comm.trans htot.tsum_eq)
  refine hswap.congr_fun fun ij => ?_
  rw [pairLengthProb, ← tsum_mul_left]
  exact tsum_congr fun k => by dsimp [F]; ring

/-- For `b,d,w,u,v ≥ 0` and any initial length `M`, mixing over the common ancestor gives
nonnegative pair masses whose sum over all pairs of leaf lengths is one.

Hypotheses: `b,d,w,u,v ≥ 0`; `M` is any natural number.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, equation (25); normalization derived here. -/
theorem pairLengthProb_probability {b d w u v : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (M : ℕ) :
    (∀ ij, 0 ≤ pairLengthProb b d w u v M ij) ∧ HasSum (pairLengthProb b d w u v M) 1 := by
  refine ⟨fun ij => tsum_nonneg fun k => mul_nonneg (transitionProb_nonneg hb hd hw M k)
    (mul_nonneg (transitionProb_nonneg hb hd hu k ij.1)
      (transitionProb_nonneg hb hd hv k ij.2)), ?_⟩
  simpa using mixedMoment (M := M) (f := fun _ => 1) (g := fun _ => 1)
    (A := fun _ => 1) (C := fun _ => 1) hb hd hw hu hv (fun _ => zero_le_one)
    (fun _ => zero_le_one) (fun k => by simpa using hasSum_transitionProb hb hd hu k)
    (fun k => by simpa using hasSum_transitionProb hb hd hv k)
    (by simpa using hasSum_transitionProb hb hd hw M)

private lemma covariance_eq {b d w u v : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (M : ℕ) :
    let B := exp ((b - d) * w)
    lengthCovariance (pairLengthProb b d w u v M) = exp ((b - d) * (u + v)) *
      (m₂ M B (tailOdds b d w) - (M * B) ^ 2) := by
  let U := exp ((b - d) * u)
  let V := exp ((b - d) * v)
  let B := exp ((b - d) * w)
  let S := m₂ M B (tailOdds b d w)
  have hw₁ := hasSum_mul_transitionProb hb hd hw M
  have hw₂ := (transition_moments hb hd hw M).1
  have hu₁ := hasSum_mul_transitionProb hb hd hu
  have hv₁ := hasSum_mul_transitionProb hb hd hv
  have hu₀ (k : ℕ) : HasSum (fun i => 1 * transitionProb b d u k i) 1 := by
    simpa using hasSum_transitionProb hb hd hu k
  have hv₀ (k : ℕ) : HasSum (fun i => 1 * transitionProb b d v k i) 1 := by
    simpa using hasSum_transitionProb hb hd hv k
  have hxy := mixedMoment hb hd hw hu hv Nat.cast_nonneg Nat.cast_nonneg hu₁ hv₁
    (m := S * (U * V)) (M := M) (by
      refine (hw₂.mul_right (U * V)).congr_fun fun k => ?_
      dsimp [U, V]; ring)
  have hx := mixedMoment hb hd hw hu hv Nat.cast_nonneg (fun _ => zero_le_one) hu₁ hv₀
    (m := (M * B) * U) (M := M) (by
      refine (hw₁.mul_right U).congr_fun fun k => ?_
      dsimp [U]; ring)
  have hy := mixedMoment hb hd hw hu hv (fun _ => zero_le_one) Nat.cast_nonneg hu₀ hv₁
    (m := (M * B) * V) (M := M) (by
      refine (hw₁.mul_right V).congr_fun fun k => ?_
      dsimp [V]; ring)
  simp only [mul_one, one_mul] at hx hy
  rw [lengthCovariance, hxy.tsum_eq, hx.tsum_eq, hy.tsum_eq, mul_add, exp_add]
  change S * (U * V) - (M * B * U) * (M * B * V) = U * V * (S - (M * B) ^ 2)
  ring

/-- **Pairwise distance from length covariance.** For positive distinct insertion and
deletion rates `b,d`, nonnegative shared and pendant durations `w,u,v` and `M ≠ 0`, let
`S = (w+u)+(w+v)` be the sum of the root depths. The path distance `D=u+v` satisfies
`exp(-(d-b)D/2) = (d-b)/(M(b+d)) exp((d-b)S/2) Cov + exp(-(d-b)S/2)`, and the fork
is at depth `(S-D)/2`. The covariance uses the joint law, not an independent product of
leaf marginals. No ultrametric or stationarity assumption is made.

Hypotheses: `0 < b`, `0 < d`, `b ≠ d`, `0 ≤ w`, `0 ≤ u`, `0 ≤ v`, `M ≠ 0`.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Theorem 5, equations (9), (10), (25). -/
theorem pairwise_distance {b d w u v : ℝ} (hb : 0 < b) (hd : 0 < d) (hne : b ≠ d)
    (hw : 0 ≤ w) (hu : 0 ≤ u) (hv : 0 ≤ v) {M : ℕ} (hM : M ≠ 0) :
    let S := (w + u) + (w + v)
    exp (-(d - b) * (u + v) / 2) = (d - b) / (M * (b + d)) * exp ((d - b) * S / 2) *
      lengthCovariance (pairLengthProb b d w u v M) + exp (-(d - b) * S / 2) ∧
      w = (S - (u + v)) / 2 := by
  dsimp only
  refine ⟨?_, by ring⟩
  let S := (w + u) + (w + v)
  let B := exp ((b - d) * w)
  let F := exp (-(d - b) * (u + v) / 2)
  let G := exp (-(d - b) * S / 2)
  have hvv : m₂ M B (tailOdds b d w) - (M * B) ^ 2 =
      M * B * (b + d) / (d - b) * (1 - B) := by
    have h := odds_mul_diff hb.le hw hne
    change tailOdds b d w * (b - d) = b * (B - 1) at h
    have hvar : 1 + 2 * tailOdds b d w - B = (b + d) * (1 - B) / (d - b) := by
      rw [eq_div_iff (sub_ne_zero.mpr hne.symm)]
      linear_combination -2 * h
    calc m₂ M B (tailOdds b d w) - (M * B) ^ 2 = M * B * (1 + 2 * tailOdds b d w - B) := by
          unfold m₂; ring
      _ = _ := by rw [hvar]; ring
  have hGF : exp ((b - d) * (u + v)) * B = G * F := by
    dsimp [B, G, F, S]; rw [← exp_add, ← exp_add]; congr 1; ring
  have hGG : exp ((b - d) * (u + v)) * B * B = G * G := by
    dsimp [B, G, S]; simp only [← exp_add]; congr 1; ring
  have hc : lengthCovariance (pairLengthProb b d w u v M) =
      M * (b + d) / (d - b) * G * (F - G) := by
    rw [covariance_eq hb.le hd.le hw hu hv, hvv]
    linear_combination (M * (b + d) / (d - b)) * (hGF - hGG)
  have hi : exp ((d - b) * S / 2) = G⁻¹ := by
    dsimp [G]; rw [← exp_neg]; congr 1; ring
  change F = (d - b) / (M * (b + d)) * exp ((d - b) * S / 2) * _ + G
  rw [hi, hc]
  field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast hM, (add_pos hb hd).ne',
    sub_ne_zero.mpr hne.symm, show G ≠ 0 from (exp_pos _).ne']
  ring

/-- Binary letter mass: `p` on zero (`false`) and `1-p` on one. This is a probability law
when `0 ≤ p ≤ 1`.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Definition 1. -/
def digitMass (p : ℝ) (s : Bool) : ℝ := if s then 1 - p else p

/-- The product of the letter masses of a fixed word (empty product one). For `0 ≤ p ≤ 1`
this is its conditional mass among words of its length with independent letters.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Definition 1 and §7.3. -/
def iidMass (p : ℝ) (ys : List Bool) : ℝ := (ys.map (digitMass p)).prod

/-- One ordinary founder, initially `s`, leaves no word with probability `α` (extinction).
For a nonempty word `a::ys` the mass is `(1-q)q^|ys|` times the product of the letter
frequencies in `ys`, times `ψ 1[a=s]+(1-α-ψ)π(a)`. Here `α` and `q` are Kendall's
extinction probability and geometric ratio, `ψ=exp(-(d+ν)t)`, and `π(false)=p`.
This is the transition mass for nonnegative birth, death and resampling rates `b,d,ν`,
`t ≥ 0` and `0 ≤ p ≤ 1`; a surviving original site stays leftmost in its family.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Definition 1, §7.3, probabilities
immediately before (38); Thorne, Kishino and Felsenstein, doi:10.1007/BF02193625, (8)–(10). -/
def founderWordProb (b d ν p t : ℝ) (s : Bool) : List Bool → ℝ
  | [] => extinctionProb b d t
  | a :: ys =>
    let q := geomRatio b d t
    let ψ := exp (-(d + ν) * t)
    (1 - q) * q ^ ys.length * (ψ * (if a = s then 1 else 0) +
      (1 - extinctionProb b d t - ψ) * digitMass p a) * iidMass p ys

/-- Binary transition mass from `x` to `y`: concatenate independent founder families in
ancestral order, summing over all splits of `y` into a prefix and a suffix at each founder.
From the empty root only the empty word is possible. The probability interpretation is for
`b,d,ν,t ≥ 0` and `p ∈ [0,1]`, with no immortal link.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Definition 1 and §7.3 (independent
ordinary-site families); the ordered convolution is derived here. -/
def wordProb (b d ν p t : ℝ) : List Bool → List Bool → ℝ
  | [], y => if y = [] then 1 else 0
  | s :: xs, y => ∑ ij ∈ Finset.antidiagonal y.length,
      founderWordProb b d ν p t s (y.take ij.1) * wordProb b d ν p t xs (y.drop ij.1)

/-- Sum `f` over all binary words of length `n`, by separating the first bit at each step.
Applied to a word mass function this gives its length marginal.

Sources: derived here from the binary state space of Xue, Legried and Fan,
arXiv:2410.09620v2, Definition 1. -/
def sumWords : ℕ → (List Bool → ℝ) → ℝ
  | 0, f => f []
  | n + 1, f => sumWords n (fun w => f (false :: w)) + sumWords n (fun w => f (true :: w))

private lemma sumWords_congr (n : ℕ) {f g : List Bool → ℝ}
    (h : ∀ w, w.length = n → f w = g w) : sumWords n f = sumWords n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    exact congrArg₂ (· + ·) (ih fun w hw => h (false :: w) (by simp [hw]))
      (ih fun w hw => h (true :: w) (by simp [hw]))

private lemma sumWords_mul (n : ℕ) (r : ℝ) (f : List Bool → ℝ) :
    sumWords n (fun w => r * f w) = r * sumWords n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumWords, ih, mul_add]

private lemma sumWords_sum {α : Type*} (s : Finset α) (f : α → List Bool → ℝ) (n : ℕ) :
    sumWords n (fun w => ∑ a ∈ s, f a w) = ∑ a ∈ s, sumWords n (f a) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [sumWords, ih, Finset.sum_add_distrib]

private lemma sumWords_split (i j : ℕ) (f g : List Bool → ℝ) :
    sumWords (i + j) (fun w => f (w.take i) * g (w.drop i)) = sumWords i f * sumWords j g := by
  induction i generalizing f with
  | zero => simpa [sumWords] using sumWords_mul j (f []) g
  | succ i ih =>
    simp only [Nat.succ_add, sumWords, List.take_succ_cons, List.drop_succ_cons, add_mul]
    exact congrArg₂ (· + ·) (ih (fun y => f (false :: y))) (ih (fun y => f (true :: y)))

private lemma sumWords_iid (p : ℝ) (n : ℕ) : sumWords n (iidMass p) = 1 := by
  induction n with
  | zero => simp [sumWords, iidMass]
  | succ n ih =>
    change sumWords n (fun w => digitMass p false * iidMass p w) +
      sumWords n (fun w => digitMass p true * iidMass p w) = 1
    rw [sumWords_mul, sumWords_mul, ih]; simp [digitMass]

private lemma sumWords_founder (b d ν p t : ℝ) (s : Bool) (n : ℕ) :
    sumWords n (founderWordProb b d ν p t s) = prob b d t n := by
  cases n with
  | zero => rfl
  | succ n =>
    let q := geomRatio b d t
    let ψ := exp (-(d + ν) * t)
    let a := extinctionProb b d t
    have part (z : Bool) : sumWords n (fun w => founderWordProb b d ν p t s (z :: w)) =
        (1 - q) * q ^ n * (ψ * (if z = s then 1 else 0) + (1 - a - ψ) * digitMass p z) := by
      trans sumWords n (fun w => ((1 - q) * q ^ n *
        (ψ * (if z = s then 1 else 0) + (1 - a - ψ) * digitMass p z)) * iidMass p w)
      · exact sumWords_congr n fun w hw => by simp only [founderWordProb, hw]; rfl
      · rw [sumWords_mul, sumWords_iid, mul_one]
    rw [sumWords, part, part]
    cases s <;> simp [digitMass, prob, q, a] <;> ring

/-- For each initial word `x`, summing its transition masses over all words of length `n`
gives exactly the `|x|`-founder linear birth–death transition mass. This algebraic identity
holds for all real arguments; the probability interpretation has `b,d,ν,t ≥ 0` and
`0 ≤ p ≤ 1`. In particular the length marginal does not depend on the digits, the letter
frequencies, or the substitution rate.

Hypotheses: none beyond real parameters, a binary word and a natural length.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, §2 following Definition 2 and §4.1; the
algebraic extension to arbitrary real parameters, including negative substitution rates, is
derived here. -/
theorem wordProb_length (b d ν p t : ℝ) (x : List Bool) (n : ℕ) :
    sumWords n (wordProb b d ν p t x) = transitionProb b d t x.length n := by
  induction x generalizing n with
  | nil =>
    cases n with
    | zero => simp [sumWords, wordProb, transitionProb]
    | succ n =>
      have h (z : Bool) : sumWords n (fun w => wordProb b d ν p t [] (z :: w)) = 0 := by
        simpa [wordProb] using sumWords_mul n 0 (fun _ => 0)
      simp [sumWords, h, transitionProb]
  | cons s xs ih =>
    trans sumWords n (fun w => ∑ ij ∈ Finset.antidiagonal n,
      founderWordProb b d ν p t s (w.take ij.1) * wordProb b d ν p t xs (w.drop ij.1))
    · exact sumWords_congr n fun w hw => by simp only [wordProb, hw]
    rw [sumWords_sum]
    apply Finset.sum_congr rfl
    intro ij hij
    rw [← Finset.mem_antidiagonal.mp hij, sumWords_split, sumWords_founder, ih]

private lemma founder_memory_le {b d ν t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hν : 0 ≤ ν)
    (ht : 0 ≤ t) : exp (-(d + ν) * t) ≤ 1 - extinctionProb b d t := by
  let A := extinctionProb b d
  let F (s : ℝ) := exp (d * s) * (1 - A s)
  have der (s : ℝ) (hs : 0 ≤ s) : HasDerivAt F (exp (d * s) * b * A s * (1 - A s)) s := by
    have ha := hasDerivAt_extinctionProb hb hd hs
    convert (((hasDerivAt_id' s).const_mul d).exp.mul (ha.const_sub 1)) using 1
    dsimp [A]; ring
  have mono : MonotoneOn F (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun s hs => (der s hs).continuousAt.continuousWithinAt)
    (fun s hs => (der s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      have hs' : 0 ≤ s := interior_subset hs
      rw [(der s hs').deriv]
      exact mul_nonneg (mul_nonneg (mul_nonneg (exp_pos _).le hb)
        (extinctionProb_nonneg hb hd hs')) (one_sub_extinctionProb_pos hb hd hs').le)
  have bound := mono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht
  have hzero : A 0 = 0 := by simp [A, extinctionProb]
  change exp (d * 0) * (1 - A 0) ≤ exp (d * t) * (1 - A t) at bound
  simp only [mul_zero, exp_zero, hzero, sub_zero, one_mul] at bound
  calc exp (-(d + ν) * t) ≤ exp (-(d * t)) := by apply exp_le_exp.mpr; nlinarith
    _ ≤ 1 - A t := by
      rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
      simpa only [mul_comm] using bound

/-- For nonnegative birth, death and resampling rates, time `t ≥ 0`, and a binary letter
frequency `p ∈ [0,1]`, the masses from each initial word are nonnegative and normalized:
summing over all words grouped by length gives one, including from the empty word.

Hypotheses: `b,d,ν,t ≥ 0`, `0 ≤ p ≤ 1`; the initial binary word may be empty.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Definition 1 and §7.3; the cases of
zero rates or equal insertion and deletion rates are derived here. -/
theorem wordProb_probability {b d ν p t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (hν : 0 ≤ ν)
    (hp : p ∈ Set.Icc 0 1) (ht : 0 ≤ t) (x : List Bool) :
    (∀ y, 0 ≤ wordProb b d ν p t x y) ∧ HasSum (fun n => sumWords n (wordProb b d ν p t x)) 1 := by
  have hπ (s : Bool) : 0 ≤ digitMass p s := by cases s <;> simp [digitMass, hp.1, hp.2]
  have hq : 0 < 1 - geomRatio b d t := by
    apply pos_of_mul_pos_right (a := exp ((b - d) * t)) _ (exp_pos _).le
    rw [← survival_identity hb ht]; exact one_sub_extinctionProb_pos hb hd ht
  have hq₀ : 0 ≤ geomRatio b d t := by
    have h := prob_nonneg hb hd ht 2
    simp only [prob, pow_one] at h
    exact nonneg_of_mul_nonneg_right h (mul_pos (one_sub_extinctionProb_pos hb hd ht) hq)
  have htail (ys : List Bool) : 0 ≤ iidMass p ys := by
    induction ys with
    | nil => simp [iidMass]
    | cons z ys ih => exact mul_nonneg (hπ z) ih
  have hfound (s : Bool) (ys : List Bool) : 0 ≤ founderWordProb b d ν p t s ys := by
    cases ys with
    | nil => exact extinctionProb_nonneg hb hd ht
    | cons z ys =>
      have hmem := sub_nonneg.mpr (founder_memory_le hb hd hν ht)
      exact mul_nonneg (mul_nonneg (mul_nonneg hq.le (pow_nonneg hq₀ _))
        (add_nonneg (mul_nonneg (exp_pos _).le (by split <;> norm_num))
          (mul_nonneg hmem (hπ z)))) (htail ys)
  refine ⟨?_, by simpa only [wordProb_length] using hasSum_transitionProb hb hd ht x.length⟩
  induction x with
  | nil => intro y; simp only [wordProb]; split <;> norm_num
  | cons s xs ih =>
    exact fun y => Finset.sum_nonneg fun ij _ => mul_nonneg (hfound _ _) (ih _)

/-- A nonempty initial word, nonnegative indel rates and a nonnegative leaf depth suffice to
recover `(M,dt,bt)` from the binary word law by summing over words of each length and decoding
its moments. Neither the substitution rate nor the letter frequencies are inputs to the
inverse; the identity in those two arguments is algebraic and in particular holds throughout
the probability domain `ν ≥ 0`, `0 ≤ p ≤ 1`.

Hypotheses: `b,d,t ≥ 0` and `x` nonempty; `ν,p` are arbitrary reals in the identity.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, Theorems 1–2; the zero and equal indel
rate cases and the algebraic extension to arbitrary real `ν,p`, including negative substitution
rates, are derived here. -/
theorem decodeLength_wordProb {b d t : ℝ} (hb : 0 ≤ b) (hd : 0 ≤ d) (ht : 0 ≤ t)
    (ν p : ℝ) {x : List Bool} (hx : x ≠ []) :
    decodeLength (lengthMoments (fun n => sumWords n (wordProb b d ν p t x))) =
      ((x.length : ℝ), d * t, b * t) := by
  have hM : x.length ≠ 0 := fun h => hx (List.length_eq_zero_iff.mp h)
  simpa only [wordProb_length] using decodeLength_lengthMoments hb hd ht hM

/-- A rooted binary metric tree on `n` labelled leaves: its clades form a binary hierarchy
on `Fin n`. Each proper clade carries its strictly positive incoming edge length; the root
clade and all nonclades carry weight zero. Thus neither arbitrary internal labels nor sibling
order enter the representation, and there are no unobservable unary vertices or zero edges.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, §2 and Theorem 5; Semple and Steel,
*Phylogenetics* (2003), rooted hierarchies. -/
structure MetricPhylogeny (n : ℕ) where
  /-- The clades, including the root and the singletons.
  Sources: Semple and Steel, *Phylogenetics* (2003), rooted hierarchies. -/
  clades : Finset (Finset (Fin n))
  /-- The clades form a binary hierarchy on all labels.
  Sources: Semple and Steel, *Phylogenetics* (2003), rooted hierarchies. -/
  binary : MathlibExt.Biology.Phylogenetics.UnrootedTreeCount.IsBinaryHierarchy Finset.univ clades
  /-- Length of the edge entering a clade, zero for the root and nonclades.
  Sources: Xue, Legried and Fan, arXiv:2410.09620v2, §2 (metric tree). -/
  edge : Finset (Fin n) → ℝ
  /-- Every nonroot clade has a strictly positive incoming edge length.
  Sources: Xue, Legried and Fan, arXiv:2410.09620v2, §2 (metric tree). -/
  edge_pos : ∀ C ∈ clades, C ≠ Finset.univ → 0 < edge C
  /-- The root and nonclades have no incoming edge.
  Sources: Xue, Legried and Fan, arXiv:2410.09620v2, §2 (rooted tree); zero convention here. -/
  edge_zero : ∀ C, C ∉ clades ∨ C = Finset.univ → edge C = 0

/-- The depth shared by `u,v` is the sum of the lengths of the edges whose clades contain
both labels; for `u=v` this is the entire root-to-leaf depth of `u`.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, §4.4, common ancestor `w`, equation (10). -/
def MetricPhylogeny.sharedDepth {n : ℕ} (T : MetricPhylogeny n) (u v : Fin n) : ℝ :=
  ∑ C ∈ T.clades, if u ∈ C ∧ v ∈ C then T.edge C else 0

/-- The joint mass for leaves `u,v` of a binary metric tree, from a deterministic length `M`
with per-site birth and death rates `b,d ≥ 0`. The stem ends at their common ancestor and
the two remaining durations are their respective root depths less the shared depth.
Identical labels have two zero remaining durations.

Sources: Xue, Legried and Fan, arXiv:2410.09620v2, equation (25). -/
def MetricPhylogeny.leafPair {n : ℕ} (T : MetricPhylogeny n) (b d : ℝ) (M : ℕ)
    (u v : Fin n) : ℕ × ℕ → ℝ :=
  let w := T.sharedDepth u v
  pairLengthProb b d w (T.sharedDepth u u - w) (T.sharedDepth v v - w) M

end

end TKF91

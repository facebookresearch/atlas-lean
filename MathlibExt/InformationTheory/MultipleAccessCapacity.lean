/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.RandomCodingBound
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

/-!
# Two-user discrete memoryless multiple-access channels

A channel `W : α × β → PMF γ` takes one input from each sender and returns a law on the finite
output alphabet `γ`. Both input alphabets may be finite as in the discrete memoryless MAC;
the definitions do not require their finiteness. Block probabilities multiply the single-use
probabilities, using `RandomCodingBound.blockTransition` on paired inputs.

The two encoders in `MACCode` see their own messages only. The decoder estimates both messages;
`MACCode.averageError` averages the probability of at least one wrong estimate over independent
uniform messages. `macBlockAchievableRates` uses nonnegative rates in bits per channel use and
lower bounds on the two message sizes. `macCapacityRegion` intersects, over positive error
tolerances, the closures of the corresponding sets of rates achievable for all large lengths.

## References

* Yury Polyanskiy and Yihong Wu, *Lecture Notes on Information Theory*, MIT 6.441,
  Spring 2016, Definition 26.1, pp. 268–269. The channel is specialized to the memoryless
  case, and the two integer message sizes are bounded below by the corresponding real powers.
  <https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/5d8f16adc3385c9ff2975b121bd620e4_MIT6_441S16_course_notes.pdf>
* `MathlibExt.InformationTheory.RandomCodingBound.blockTransition` gives the block law;
  its `sum_blockInputProb` uses the same product normalization as the success formula here.
-/

namespace InformationTheory

open Filter
open MathlibExt.InformationTheory.RandomCodingBound
open scoped BigOperators

/-- **Two-user block code.** For positive block length `n` and positive message sizes `M₁` and
`M₂`, each encoder maps its own message to a word of length `n` over its input alphabet. The
joint decoder maps an output word of length `n` to a pair of messages. The encoders need not
be injective. See Polyanskiy and Wu, Definition 26.1, pp. 268–269. -/
structure MACCode (α β γ : Type*) (n M₁ M₂ : ℕ) where
  /-- The block length is positive. -/
  blocklength_pos : 0 < n
  /-- The first sender has at least one message. -/
  messages₁_pos : 0 < M₁
  /-- The second sender has at least one message. -/
  messages₂_pos : 0 < M₂
  /-- The first sender's encoder, which sees only its own message. -/
  encode₁ : Fin M₁ → Fin n → α
  /-- The second sender's encoder, which sees only its own message. -/
  encode₂ : Fin M₂ → Fin n → β
  /-- The joint decoder, which sees the full output word. -/
  decode : (Fin n → γ) → Fin M₁ × Fin M₂

variable {α β γ : Type*} [Fintype γ]

namespace MACCode

/-- **Average error probability of a two-user code.** For each message pair, sum the memoryless
block probabilities of the output words decoded to a different pair, then average over the
`M₁ * M₂` equally likely pairs (independent uniform messages). The output alphabet is finite;
no finiteness hypothesis is needed for the input alphabets. See Polyanskiy and Wu, Definition
26.1, pp. 268–269. -/
noncomputable def averageError {n M₁ M₂ : ℕ} (c : MACCode α β γ n M₁ M₂)
    (W : α × β → PMF γ) : ℝ :=
  (∑ m : Fin M₁ × Fin M₂, ∑ y : Fin n → γ,
      if c.decode y = m then 0
      else blockTransition W (fun i => (c.encode₁ m.1 i, c.encode₂ m.2 i)) y) /
    ((M₁ : ℝ) * M₂)

/-- **Average error from the decoder's success probabilities.** For a code on a channel with a
finite output alphabet, each output word contributes to correct decoding only for the pair the
decoder returns on that word. Average error is one minus the sum of these pairs' block
probabilities for the corresponding output words, divided by `M₁ * M₂`. -/
theorem averageError_eq_one_sub {n M₁ M₂ : ℕ} (c : MACCode α β γ n M₁ M₂)
    (W : α × β → PMF γ) :
    c.averageError W = 1 - (∑ y : Fin n → γ, ∏ i,
      ((W (c.encode₁ (c.decode y).1 i, c.encode₂ (c.decode y).2 i)) (y i)).toReal) /
      ((M₁ : ℝ) * M₂) := by
  classical
  let P (m : Fin M₁ × Fin M₂) (y : Fin n → γ) : ℝ :=
    blockTransition W (fun i => (c.encode₁ m.1 i, c.encode₂ m.2 i)) y
  have htotal (m : Fin M₁ × Fin M₂) : ∑ y, P m y = 1 := by
    dsimp only [P, blockTransition]
    rw [← Fintype.prod_sum (fun (i : Fin n) (z : γ) =>
      ((W (c.encode₁ m.1 i, c.encode₂ m.2 i)) z).toReal)]
    simp only [MathlibExt.InformationTheory.GallagerExponent.sum_toReal_eq_one,
      Finset.prod_const_one]
  have herror (m : Fin M₁ × Fin M₂) :
      (∑ y, if c.decode y = m then 0 else P m y) =
        1 - ∑ y, if c.decode y = m then P m y else 0 := by
    rw [← htotal m, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp
  have hsuccess :
      (∑ m : Fin M₁ × Fin M₂, ∑ y : Fin n → γ, if c.decode y = m then P m y else 0) =
        ∑ y, P (c.decode y) y := by
    rw [Finset.sum_comm]
    simp
  have hsize : (M₁ : ℝ) * M₂ ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr c.messages₁_pos.ne')
      (Nat.cast_ne_zero.mpr c.messages₂_pos.ne')
  change (∑ m, ∑ y, if c.decode y = m then 0 else P m y) / ((M₁ : ℝ) * M₂) =
    1 - (∑ y, P (c.decode y) y) / ((M₁ : ℝ) * M₂)
  simp_rw [herror]
  simp only [Finset.sum_sub_distrib, hsuccess, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_mul, sub_div,
    div_self hsize]

end MACCode

/-- **Finite-block achievable rate pairs.** For a two-user memoryless channel `W` with finite
output alphabet, `R = (R₁, R₂)` is in this set at length `n` and error tolerance `ε` if both
rates are nonnegative and there is a code of length `n` with positive integer message sizes
`M₁ ≥ 2^(n R₁)` and `M₂ ≥ 2^(n R₂)` and average error at most `ε`. Codes require `n > 0`, so the
set is empty at length zero. See Polyanskiy and Wu, Definition 26.1, pp. 268–269. -/
def macBlockAchievableRates (W : α × β → PMF γ) (n : ℕ) (ε : ℝ) : Set (ℝ × ℝ) :=
  {r | 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ (M₁ M₂ : ℕ) (c : MACCode α β γ n M₁ M₂),
    (2 : ℝ) ^ ((n : ℝ) * r.1) ≤ (M₁ : ℝ) ∧
    (2 : ℝ) ^ ((n : ℝ) * r.2) ≤ (M₂ : ℝ) ∧ c.averageError W ≤ ε}

/-- **Membership in the finite-block rate set.** Both rates must be nonnegative and a code at
length `n` must meet both message-size lower bounds and the average-error upper bound. -/
theorem mem_macBlockAchievableRates_iff {W : α × β → PMF γ} {n : ℕ} {ε : ℝ} {r : ℝ × ℝ} :
    r ∈ macBlockAchievableRates W n ε ↔
      0 ≤ r.1 ∧ 0 ≤ r.2 ∧ ∃ (M₁ M₂ : ℕ) (c : MACCode α β γ n M₁ M₂),
        (2 : ℝ) ^ ((n : ℝ) * r.1) ≤ (M₁ : ℝ) ∧
        (2 : ℝ) ^ ((n : ℝ) * r.2) ≤ (M₂ : ℝ) ∧ c.averageError W ≤ ε :=
  Iff.rfl

/-- **Downward closure of finite-block achievable rates in the nonnegative quadrant.** A
coordinatewise smaller pair of nonnegative rates uses the same code at the same length and
error tolerance. -/
theorem macBlockAchievableRates_downward {W : α × β → PMF γ} {n : ℕ} {ε : ℝ} {r s : ℝ × ℝ}
    (hr : r ∈ macBlockAchievableRates W n ε) (hs₁ : 0 ≤ s.1) (hs₂ : 0 ≤ s.2)
    (h₁ : s.1 ≤ r.1) (h₂ : s.2 ≤ r.2) : s ∈ macBlockAchievableRates W n ε := by
  obtain ⟨_, _, M₁, M₂, c, hM₁, hM₂, he⟩ := mem_macBlockAchievableRates_iff.mp hr
  have hpow {x y : ℝ} (h : x ≤ y) : (2 : ℝ) ^ ((n : ℝ) * x) ≤ 2 ^ ((n : ℝ) * y) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  exact mem_macBlockAchievableRates_iff.mpr ⟨hs₁, hs₂, M₁, M₂, c,
    (hpow h₁).trans hM₁, (hpow h₂).trans hM₂, he⟩

/-- **Operational capacity region of a two-user discrete memoryless channel.** With a finite
output alphabet, take for every real `ε > 0` the set of rate pairs in
`macBlockAchievableRates W n ε` for all sufficiently large natural `n`, then take its closure
in `ℝ × ℝ`. Intersect these closures. See Polyanskiy and Wu, Definition 26.1, pp. 268–269. -/
def macCapacityRegion (W : α × β → PMF γ) : Set (ℝ × ℝ) :=
  ⋂ ε > (0 : ℝ), closure {r | ∀ᶠ n in atTop, r ∈ macBlockAchievableRates W n ε}

/-- **Capacity-region membership.** At every strictly positive error tolerance, a capacity
rate pair lies in the closure of the rates achievable at all sufficiently large block lengths. -/
theorem mem_macCapacityRegion_iff {W : α × β → PMF γ} {r : ℝ × ℝ} :
    r ∈ macCapacityRegion W ↔
      ∀ ε > 0, r ∈ closure {s | ∀ᶠ n in atTop, s ∈ macBlockAchievableRates W n ε} := by
  simp only [macCapacityRegion, Set.mem_iInter]

end InformationTheory

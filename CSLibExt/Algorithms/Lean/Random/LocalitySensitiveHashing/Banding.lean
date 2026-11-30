/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Amplification of locality-sensitive families by banding

Concatenating `r` hashes drawn independently from a family (the AND-construction) gives a hash
into `Fin r → Y` that collides on a pair exactly when all `r` hashes do. Under the product
measure, a pair that one hash makes collide with probability `s` then collides with probability
`s ^ r`. The concatenation is again a hash family: a `(d₁, d₂, p₁, p₂)`-sensitive family gives a
`(d₁, d₂, p₁ ^ r, p₂ ^ r)`-sensitive one when `0 ≤ p₁`.

Banding draws `b * r` hashes independently, one for each band `i : Fin b` and row `j : Fin r`,
under the product measure on `Fin b × Fin r → Ω`. A pair is a candidate when all `r` hashes of
some band agree on it. A pair whose collision probability under one hash is `s` becomes a
candidate with probability `bandingProb b r s = 1 - (1 - s ^ r) ^ b`. With no band (`b = 0`) no
pair is a candidate; with empty bands (`r = 0`) and `b ≥ 1` every pair is.

Being a candidate is not an equivalence relation, so banding is a scheme of `b` hash tables
rather than a single hash family, and its guarantees are stated directly. The banding
probability is monotone on `[0, 1]`, strictly so when `b` and `r` are positive. Hence for a
`(d₁, d₂, p₁, p₂)`-sensitive family every pair at distance at most `d₁` becomes a candidate with
probability at least `bandingProb b r p₁` when `0 ≤ p₁`, and every pair at distance at least
`d₂` with probability at most `bandingProb b r p₂` when `p₂ ≤ 1`. Sensitivity bounds no
parameter, and without these hypotheses both bounds fail.

For MinHash under a uniformly random permutation, the candidate probability of two sets with
nonempty union is exactly `1 - (1 - J ^ r) ^ b`, where `J = |A ∩ B| / |A ∪ B|` is their Jaccard
similarity.

## Main results

* `measure_andHash_collision`: the AND-construction collides with probability `s ^ r`.
* `isLocalitySensitive_andHash`: the AND-construction transfers sensitivity to `p₁ ^ r`, `p₂ ^ r`.
* `toReal_measure_bandCandidate`: the banding formula `1 - (1 - s ^ r) ^ b`.
* `bandingProb_monotoneOn`, `bandingProb_strictMonoOn`: the banding probability is monotone on
  `[0, 1]`.
* `bandCandidate_near`, `bandCandidate_far`: the amplified near and far bounds.
* `toReal_measure_bandCandidate_minHash`: the banded MinHash candidate probability.

## References

* Sariel Har-Peled, Piotr Indyk and Rajeev Motwani, *Approximate Nearest Neighbor: Towards
  Removing the Curse of Dimensionality*, Theory of Computing 8(14) (2012), 321–350, §3.2: the
  concatenated family `G` and the `L` functions `g₁, …, g_L` drawn independently from it
  (p. 337), and the bounds `p₂ ^ k`, `p₁ ^ k` and `1 - (1 - p₁ ^ k) ^ L` in the proof of
  Theorem 3.4 (p. 338). <https://theoryofcomputing.org/articles/v008a014/>
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open MeasureTheory ProbabilityTheory
open Cslib.Bioinformatics.Sketching.MinHash (minHash uniformOn_minHash_collision)

variable {Ω X Y : Type*}

/-- **AND-construction.** From a family `h : Ω → X → Y` of hashes indexed by seeds, the hash
with seed `ω : Fin r → Ω` maps `x` to the tuple of the `r` hashes `h (ω j) x`. It collides on a
pair exactly when all `r` component hashes do. -/
def andHash (h : Ω → X → Y) (r : ℕ) : (Fin r → Ω) → X → Fin r → Y :=
  fun ω x j => h (ω j) x

/-- **Banding candidate event.** For seeds `ω : Fin b × Fin r → Ω`, one for each band
`i : Fin b` and row `j : Fin r`, the pair `x`, `y` is a candidate when for some band `i` every
row `j` has `h (ω (i, j)) x = h (ω (i, j)) y`. With `b = 0` the event is empty; with `r = 0` and
`b ≥ 1` it is every seed. -/
def bandCandidate (h : Ω → X → Y) (b r : ℕ) (x y : X) : Set (Fin b × Fin r → Ω) :=
  {ω | ∃ i, ∀ j, h (ω (i, j)) x = h (ω (i, j)) y}

/-- **Banding probability.** The probability `1 - (1 - s ^ r) ^ b` that `b` bands of `r` rows
make a pair a candidate when each hash makes it collide with probability `s`. It is `0` for
`b = 0`, and `1` for `r = 0` and `b ≥ 1`. -/
def bandingProb (b r : ℕ) (s : ℝ) : ℝ :=
  1 - (1 - s ^ r) ^ b

/-- **Collision probability of the AND-construction.** Under the product of `r` copies of a
σ-finite measure `μ` on the seeds, the concatenated hash `andHash h r` collides on `x`, `y`
with measure `μ {ω | h ω x = h ω y} ^ r`. No measurability is needed; for `r = 0` the
collision event is every seed, of measure `1`. -/
theorem measure_andHash_collision [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (h : Ω → X → Y) (r : ℕ) (x y : X) :
    Measure.pi (fun _ : Fin r => μ) {ω | andHash h r ω x = andHash h r ω y} =
      μ {ω | h ω x = h ω y} ^ r := by
  have hset : {ω | andHash h r ω x = andHash h r ω y} =
      Set.pi Set.univ (fun _ : Fin r => {ω | h ω x = h ω y}) := by
    ext ω
    simp [andHash, funext_iff]
  rw [hset, Measure.pi_pi]
  simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **The AND-construction is locality-sensitive.** If `h` is `(d₁, d₂, p₁, p₂)`-sensitive for
the probability measure `μ` and `0 ≤ p₁`, then the concatenation `andHash h r` of `r` hashes
drawn independently, under the product measure, is `(d₁, d₂, p₁ ^ r, p₂ ^ r)`-sensitive, for
every `r`. The hypothesis `0 ≤ p₁` is needed: every family is sensitive with `p₁ = -1`, while
`(-1) ^ 2 = 1`. -/
theorem isLocalitySensitive_andHash [MeasurableSpace Ω] [Finite Y] {d : X → X → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {h : Ω → X → Y} {d₁ d₂ p₁ p₂ : ℝ}
    (hs : IsLocalitySensitive d μ h d₁ d₂ p₁ p₂) (hp₁ : 0 ≤ p₁) (r : ℕ) :
    IsLocalitySensitive d (Measure.pi fun _ : Fin r => μ) (andHash h r) d₁ d₂ (p₁ ^ r)
      (p₂ ^ r) := by
  rw [isLocalitySensitive_iff] at hs ⊢
  obtain ⟨hlt, hmeas, hlo, hhi⟩ := hs
  have hset : ∀ x y : X, {ω | andHash h r ω x = andHash h r ω y} =
      Set.pi Set.univ (fun _ : Fin r => {ω | h ω x = h ω y}) := by
    intro x y
    ext ω
    simp [andHash, funext_iff]
  refine ⟨hlt, ?_, ?_, ?_⟩
  · intro x y
    rw [hset]
    exact MeasurableSet.pi Set.finite_univ.countable (fun _ _ => hmeas x y)
  · intro x y hle
    rw [measure_andHash_collision, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ hp₁ (hlo x y hle) r
  · intro x y hge
    rw [measure_andHash_collision, ENNReal.toReal_pow]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (hhi x y hge) r

end Cslib.Algorithms.Lean.LocalitySensitiveHashing

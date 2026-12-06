/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Random.LocalitySensitiveHashing
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LocalitySensitiveHashing

open MeasureTheory

/-- A pair is a candidate when every row agrees in at least one band. Each band is keyed by
the tuple of its hash outputs. -/
def bandingCandidate {Ω X Y : Type*} (r b : ℕ) (h : Ω → X → Y)
    (ω : Fin b × Fin r → Ω) (x y : X) : Prop :=
  ∃ band : Fin b, ∀ row : Fin r, h (ω (band, row)) x = h (ω (band, row)) y

/-- **Banding amplification of locality-sensitive hashing.** Draw `r * b` seeds independently
with the original law `μ`, using its finite product measure on `Fin b × Fin r`. A pair is a
candidate if all `r` hashes agree in some band. Its candidate event is measurable and has
probability `1 - (1 - s ^ r) ^ b`, where `s` is its single-hash collision probability.
This function is non-strictly increasing on `[0, 1]`. Thus a sensitive family with probability
bounds `p₁, p₂ ∈ [0, 1]` has the corresponding amplified lower bound for `d x y ≤ d₁` and
upper bound for `d₂ ≤ d x y`. The interval hypotheses express that these parameters are
probabilities; `IsLocalitySensitive` itself does not impose them.

Only collision events need to be measurable. The seed law may be continuous, the input type
is arbitrary, and no metric axioms are assumed. Natural row and band counts include zero.
Banding uses `b` hash tables keyed by tuples; candidacy is agreement in at least one table
and need not be an equivalence relation.

Source: J. Leskovec, A. Rajaraman and J. D. Ullman, *Mining of Massive Datasets*,
2nd ed., Cambridge University Press, 2014, §§3.4.1 and 3.6.3. -/
theorem_wanted banding_amplification {Ω X Y : Type*} [MeasurableSpace Ω] [Finite Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → X → Y) (r b : ℕ)
    (hcollision : ∀ x y, MeasurableSet {ω | h ω x = h ω y}) :
    let ν : Measure (Fin b × Fin r → Ω) := Measure.pi fun _ => μ
    let amplify : ℝ → ℝ := fun s => 1 - (1 - s ^ r) ^ b
    (∀ x y,
      MeasurableSet {ω | bandingCandidate r b h ω x y} ∧
        (ν {ω | bandingCandidate r b h ω x y}).toReal =
          amplify (μ {ω | h ω x = h ω y}).toReal) ∧
    MonotoneOn amplify (Set.Icc 0 1) ∧
    (∀ (d : X → X → ℝ) (d₁ d₂ p₁ p₂ : ℝ),
      p₁ ∈ Set.Icc 0 1 → p₂ ∈ Set.Icc 0 1 →
      IsLocalitySensitive d μ h d₁ d₂ p₁ p₂ →
        (∀ x y, d x y ≤ d₁ →
          amplify p₁ ≤ (ν {ω | bandingCandidate r b h ω x y}).toReal) ∧
        (∀ x y, d₂ ≤ d x y →
          (ν {ω | bandingCandidate r b h ω x y}).toReal ≤ amplify p₂))

end Cslib.Algorithms.Lean.LocalitySensitiveHashing

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.FirstSuccessTotalVariation
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.SetTheory.Cardinal.Finite

@[expose] public section

open MeasureTheory
open MathlibExt.Probability
open MathlibExt.Probability.TotalVariationDistance

namespace MathlibExt.Probability

/-- One uniform block of `k` independent fair bits, rejected outside `A` and mapped by `f`
on acceptance. `Sum.inl ()` records rejection. -/
noncomputable abbrev blockRejectionAttempt {S : Type*} [MeasurableSpace S]
    (k : ℕ) (A : Finset (Fin k → Bool)) (f : A → S) : Measure (Unit ⊕ S) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin k → Bool))).map fun b =>
    if h : b ∈ A then Sum.inr (f ⟨b, h⟩) else Sum.inl ()

/-- One uniform block of `Nat.clog 2 m` fair bits, read as a little-endian binary integer.
Accept values below `m`; all other values record rejection. -/
noncomputable abbrev uniformBlockAttempt (m : ℕ) : Measure (Unit ⊕ Fin m) :=
  (ProbabilityTheory.uniformOn (Set.univ : Set (Fin (Nat.clog 2 m) → Bool))).map fun b =>
    let v : ℕ := Nat.ofDigits 2 (List.ofFn fun i => (b i).toNat)
    if h : v < m then Sum.inr ⟨v, h⟩ else Sum.inl ()

/-- **Capped block rejection sampling from fair bits.** On a finite discrete output space `S`,
let `μ` be a probability measure and let `f : A → S` be onto, where `A` is a subset of the
`k`-bit blocks. Assume each fiber has cardinality `|A| * μ {s}`. Drawing at most `T` fresh
independent uniform blocks and returning the first accepted image, or a fixed `d : S` on
exhaustion, gives total variation distance at most `(1 - |A| / 2^k)^T` from `μ`.

In particular, for every `m > 0`, reading `Nat.clog 2 m = ⌈log₂ m⌉` fair bits as a binary
integer, accepting values below `m`, and retrying at most `T` times with a fixed fallback
`d : Fin m` gives distance at most `(1 / 2)^T` from the uniform law on `Fin m`.
Both clauses include `T = 0`; the refinement includes `m = 1` and zero-bit blocks. A fallback
makes the output space nonempty. Statistical distance uses the measurable-set supremum
convention of `totalVariationDist`, and fresh independent retries use `firstSuccessLaw`.

Source: ATLAS, *Capped block rejection sampling from fair bits*, for the capped statement.

Source: D. E. Knuth, *The Art of Computer Programming, Volume 2: Seminumerical Algorithms*,
third edition, Addison-Wesley, 1997, for background on random sampling.

Source: D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, version 0.6,
2023, for background on statistical distance. -/
theorem_wanted totalVariationDist_cappedBlockRejection_le :
    (∀ (S : Type*) [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
      (μ : Measure S) [IsProbabilityMeasure μ] (k : ℕ) (A : Finset (Fin k → Bool))
      (f : A → S) (hf : Function.Surjective f)
      (hfib : ∀ s : S, (Nat.card {b : A // f b = s} : ℝ) =
        (A.card : ℝ) * (μ {s}).toReal) (d : S) (T : ℕ),
      totalVariationDist (firstSuccessLaw (blockRejectionAttempt k A f) d T) μ ≤
        (1 - (A.card : ℝ) / (2 : ℝ) ^ k) ^ T) ∧
    (∀ (m : ℕ) (hm : 0 < m) (d : Fin m) (T : ℕ),
      totalVariationDist (firstSuccessLaw (uniformBlockAttempt m) d T)
        (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))) ≤ (1 / 2 : ℝ) ^ T)

end MathlibExt.Probability

end

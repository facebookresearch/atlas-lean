/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.HomozygosityMajorization
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.RenyiEntropyMostFrequentAlleleWanted

/-- Rényi entropy with the natural logarithm. For a nonnegative, normalized sequence with
finite support and `0 < α`, `α ≠ 1`, this is `log (∑ᵢ pᵢ^α) / (1 - α)`. -/
noncomputable def renyiEntropy (α : ℝ) (p : ℕ → ℝ) : ℝ :=
  Real.log (∑ᶠ i, p i ^ α) / (1 - α)

/-- **Rényi entropy bounds given the most frequent allele.** Frequencies are indexed from
`0`, as in
`majorization_bounds_of_most_frequent_allele`.
For `I ≥ 2` classes, a nonnegative, antitone, normalized sequence vanishing from `I` on,
with largest frequency `M ∈ [1/I, 1]`, has `Hα(t) ≤ Hα(p) ≤ Hα(u)` when
`0 < α < 1` or `1 < α`. Here `q = floor (1/M)`, `K = ceil (1/M)`,
`t = (M, …, M, 1 - q*M, 0, …)` with `q` initial entries `M`, and
`u = (M, (1-M)/(I-1), …, (1-M)/(I-1), 0, …)` with `I` classes.
Their entropies are respectively
`log (q*M^α + (1-q*M)^α)/(1-α)` and
`log (M^α + (I-1)*((1-M)/(I-1))^α)/(1-α)`.
Equality above holds exactly at `u`; equality below holds exactly at `t`, equivalently
at the vector with `K-1` initial entries `M`, followed by `1-(K-1)*M` and zeros.
Zero-frequency classes and `M = 1` are included.

For `0 < α < 1` and each `0 < M < 1`, entropy is unbounded above over finite-support
frequency sequences when the class count varies. For `α > 1`, every finite-support
frequency sequence satisfies `∑ᵢ pᵢ^α ≥ M^α` and
`Hα(p) ≤ α/(α-1) * log (1/M)`, independently of the class count.

Source: A. J. Aw and N. A. Rosenberg, "Bounding measures of genetic similarity and diversity
using majorization", Journal of Mathematical Biology 77 (2018), 711–737, Section 3,
Theorem 3.9, Eqs. 3.11–3.12 and 3.17–3.18, Corollary 3.19,
https://doi.org/10.1007/s00285-018-1226-x. -/
theorem_wanted renyi_entropy_bounds_of_most_frequent_allele (α : ℝ)
    (hα : (0 < α ∧ α < 1) ∨ 1 < α) :
    (∀ (I : ℕ) (p : ℕ → ℝ) (hI : 2 ≤ I) (hp : ∀ i, 0 ≤ p i)
        (hanti : Antitone p) (hclasses : ∀ i, I ≤ i → p i = 0)
        (hsum : ∑ᶠ i, p i = 1) (hMlower : 1 / (I : ℝ) ≤ p 0) (hMupper : p 0 ≤ 1),
      let M := p 0
      let q : ℤ := ⌊1 / M⌋
      let K : ℤ := ⌈1 / M⌉
      let t : ℕ → ℝ := fun i =>
        if (i : ℤ) < q then M else if (i : ℤ) = q then 1 - (q : ℝ) * M else 0
      let u : ℕ → ℝ := fun i =>
        if i = 0 then M else if i < I then (1 - M) / ((I : ℝ) - 1) else 0
      renyiEntropy α t ≤ renyiEntropy α p ∧
      renyiEntropy α p ≤ renyiEntropy α u ∧
      renyiEntropy α t =
        Real.log ((q : ℝ) * M ^ α + (1 - (q : ℝ) * M) ^ α) / (1 - α) ∧
      renyiEntropy α u =
        Real.log (M ^ α + ((I : ℝ) - 1) * ((1 - M) / ((I : ℝ) - 1)) ^ α) / (1 - α) ∧
      (renyiEntropy α p = renyiEntropy α u ↔ p = u) ∧
      (renyiEntropy α p = renyiEntropy α t ↔ p = t) ∧
      (renyiEntropy α p = renyiEntropy α t ↔
        ∀ i, p i = if (i : ℤ) + 1 < K then M
          else if (i : ℤ) + 1 = K then 1 - ((K : ℝ) - 1) * M else 0)) ∧
    (α < 1 → ∀ (M : ℝ) (hMpos : 0 < M) (hMlt : M < 1) (B : ℝ),
      ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ Antitone p ∧ (Function.support p).Finite ∧
        ∑ᶠ i, p i = 1 ∧ p 0 = M ∧ B < renyiEntropy α p) ∧
    (1 < α → ∀ (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i) (hanti : Antitone p)
        (hfinite : (Function.support p).Finite) (hsum : ∑ᶠ i, p i = 1),
      p 0 ^ α ≤ ∑ᶠ i, p i ^ α ∧
      renyiEntropy α p ≤ α / (α - 1) * Real.log (1 / p 0))

end WantedExt.Biology.RenyiEntropyMostFrequentAlleleWanted

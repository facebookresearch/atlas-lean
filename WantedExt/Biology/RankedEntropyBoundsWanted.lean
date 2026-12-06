/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.RankedEntropyBounds

/-! # Shannon entropy bounds given the i-th largest abundance -/

@[expose] public section

namespace WantedExt.Biology.RankedEntropyBoundsWanted

open Real Filter

/-- The proposed maximum entropy at fixed i-th abundance `t`. -/
noncomputable def upperEntropy (n i : ℕ) (t : ℝ) : ℝ :=
  if 1 / (n : ℝ) ≤ t then
    (i : ℝ) * negMulLog t + ((n : ℝ) - i) * negMulLog ((1 - i * t) / ((n : ℝ) - i))
  else
    ((i : ℝ) - 1) * negMulLog ((1 - ((n : ℝ) - i + 1) * t) / ((i : ℝ) - 1)) +
      ((n : ℝ) - i + 1) * negMulLog t

/-- The proposed minimum entropy at fixed i-th abundance `t`, independent of `n`. -/
noncomputable def lowerEntropy (i : ℕ) (t : ℝ) : ℝ :=
  negMulLog (1 - ((i : ℝ) - 1) * t) + ((i : ℝ) - 1) * negMulLog t

/-- For `2 ≤ i ≤ n`, every nonnegative decreasing probability vector with i-th largest
abundance `t ∈ [0, 1/i]` has Shannon entropy between `lowerEntropy i t` and
`upperEntropy n i t`. Entropy uses the natural logarithm through `Real.negMulLog`, with
`h(0) = 0`. The mathematical i-th entry has zero-based index `i - 1`.

The maximum is attained by i entries `t` followed by n-i equal entries when `t ≥ 1/n`,
and by i-1 equal entries followed by n-i+1 entries `t` when `t < 1/n`. The minimum is
attained by `(1 - (i-1)t, t, …, t, 0, …, 0)`, with i-1 entries `t`. Both displayed
bounds tend to `log i` as `t` approaches `1/i` within the admissible closed interval,
and so does the entropy of any family of such vectors. In particular, for `i = 2`,
`p₂ → 1/2` forces entropy to `log 2`. The case `i = n` is included: the first upper
branch has an empty tail, whose entropy term is zero under totalized real division.

Source: M. L. Morrison and N. A. Rosenberg, "Mathematical bounds on Shannon entropy
given the abundance of the ith most abundant taxon", Journal of Mathematical Biology
87 (2023), article 76, Theorems 3–4, Equations (4)–(5), and Appendix A,
https://doi.org/10.1007/s00285-023-01997-3. -/
public theorem_wanted entropy_bounds_of_ith_entry (n i : ℕ) (hi : 2 ≤ i) (hin : i ≤ n) :
    let k : Fin n := ⟨i - 1, by omega⟩
    (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 (1 / (i : ℝ)))
      (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (hanti : Antitone p)
      (hsum : ∑ j, p j = 1) (hith : p k = t),
      lowerEntropy i t ≤ ∑ j, negMulLog (p j) ∧
        ∑ j, negMulLog (p j) ≤ upperEntropy n i t) ∧
    (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 (1 / (i : ℝ))),
      let u : Fin n → ℝ := fun j =>
        if 1 / (n : ℝ) ≤ t then
          if j.val < i then t else (1 - i * t) / ((n : ℝ) - i)
        else
          if j.val < i - 1 then (1 - ((n : ℝ) - i + 1) * t) / ((i : ℝ) - 1) else t
      (∀ j, 0 ≤ u j) ∧ Antitone u ∧ (∑ j, u j = 1) ∧ u k = t ∧
        ∑ j, negMulLog (u j) = upperEntropy n i t) ∧
    (∀ (t : ℝ) (ht : t ∈ Set.Icc 0 (1 / (i : ℝ))),
      let l : Fin n → ℝ := fun j =>
        if j.val = 0 then 1 - ((i : ℝ) - 1) * t else if j.val < i then t else 0
      (∀ j, 0 ≤ l j) ∧ Antitone l ∧ (∑ j, l j = 1) ∧ l k = t ∧
        ∑ j, negMulLog (l j) = lowerEntropy i t) ∧
    Tendsto (lowerEntropy i) (nhdsWithin (1 / (i : ℝ)) (Set.Icc 0 (1 / (i : ℝ))))
      (nhds (log (i : ℝ))) ∧
    Tendsto (upperEntropy n i) (nhdsWithin (1 / (i : ℝ)) (Set.Icc 0 (1 / (i : ℝ))))
      (nhds (log (i : ℝ))) ∧
    (∀ (p : ℝ → Fin n → ℝ)
      (hp : ∀ t ∈ Set.Icc 0 (1 / (i : ℝ)),
        (∀ j, 0 ≤ p t j) ∧ Antitone (p t) ∧ (∑ j, p t j = 1) ∧ p t k = t),
      Tendsto (fun t => ∑ j, negMulLog (p t j))
        (nhdsWithin (1 / (i : ℝ)) (Set.Icc 0 (1 / (i : ℝ)))) (nhds (log (i : ℝ))))

end WantedExt.Biology.RankedEntropyBoundsWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Monotone.Basic

/-! # STARS binomial rank statistic for gene-level hit calling -/

@[expose] public section

namespace WantedExt.Biology.StarsGeneScoreWanted

/-- Binomial mass `C(n, k) * p ^ k * (1 - p) ^ (n - k)`: the value contributed by
the gene's `k`-th passing perturbation at overall rank fraction `p` to the gene
score minimum. -/
noncomputable def starsBinomMass (n k : ℕ) (p : ℝ) : ℝ :=
  (Nat.choose n k : ℝ) * p ^ k * (1 - p) ^ (n - k)

/-- **STARS gene score**: binomial rank statistic for gene-level hit calling in
pooled perturbation screens.

`N` perturbations are ranked by a per-perturbation readout; a gene targeted by
`n` of them is scored from its `m` passing perturbations with overall ranks
`R : Fin m → ℕ` in the same order (`StrictMono`), each in `1..N` and passing the
threshold keeping the top `θ * N` (`(R i : ℝ) ≤ θ * N`). For the `k`-th passing
perturbation (`k = i.val + 1`), `p = (R i : ℝ) / N` is the fraction ranking at
least as high and `starsBinomMass n k p` is the binomial mass
`C(n, k) * p ^ k * (1 - p) ^ (n - k)`. The gene score is the minimum of these
masses over all passing `k`, including `k = 1`.

Eligibility (`o = none ↔ m < 2`): a gene receives a score (`some`) if and only
if at least two of its perturbations pass; this decides scored-ness only and
does not remove `k = 1` from the minimum.

Bounds `0 < N`, `n ≤ N`, `m ≤ n`, `0 ≤ θ ≤ 1`, ranks in `1..N`, strict
monotonicity and the passing inequality are standard finiteness, nonemptiness
and subset conditions implicit in the source.

Source: J. G. Doench et al., "Optimized sgRNA design to maximize activity and
minimize off-target effects of CRISPR-Cas9", Nature Biotechnology 34 (2016),
184–191, Methods "STARS", https://doi.org/10.1038/nbt.3437, PMCID: PMC4744125. -/
public def_wanted starsGeneScore (N n m : ℕ) (θ : ℝ) (R : Fin m → ℕ)
    (hN : 0 < N) (hn : n ≤ N) (hm : m ≤ n)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hR_mem : ∀ i, 1 ≤ R i ∧ R i ≤ N)
    (hR_mono : StrictMono R)
    (hR_pass : ∀ i, (R i : ℝ) ≤ θ * N) :
    { o : Option ℝ //
      (o = none ↔ m < 2) ∧
      ∀ (h : 2 ≤ m),
        o = some ((Finset.univ.image
          (fun i : Fin m => starsBinomMass n (i.val + 1) ((R i : ℝ) / (N : ℝ)))).min'
          ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ ⟨0, by omega⟩)⟩) }

end WantedExt.Biology.StarsGeneScoreWanted

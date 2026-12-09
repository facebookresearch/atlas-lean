/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Omics.ReferenceBasedDifferentialAbundance
public import Mathlib.Basic.Sign.Defs
public import MathlibExt.Probability.Statistics.MidpointMedian
import Batteries.Util.ProofWanted

/-!
# Iterative median-sign recovery of differential components

This is the noiseless procedure of Shulei Wang, “Robust differential abundance test in
compositional data”, *Biometrika* 110 (2023), 169–185, doi:10.1093/biomet/asac029;
preprint arXiv:2101.08765v3 (2022), §3.1, Theorem 1, with proof in §6.8.
The inputs are two known compositions, not sample estimates. The empirical test and its
family-wise error bound are separate results.
-/

@[expose] public section

noncomputable section

namespace WantedExt.Biology.IterativeMedianSignRecovery

open Domains.Biology.Omics.ReferenceBasedDifferentialAbundance

variable {d : ℕ}

/-- **Renormalized difference.** For two real vectors and a finite set `V`, the value at `i` is
`Q₁ i / (∑ j ∈ V, Q₁ j) − Q₂ i / (∑ j ∈ V, Q₂ j)`, with division by zero giving zero.
Under the hypotheses of `noiseless_median_sign_recovery`, each survivor set reached contains the
nonempty reference set `I₀`, on which both compositions are positive, so both denominators are
positive. Positivity is not assumed for arbitrary inputs to this definition.

Source: S. Wang, arXiv:2101.08765v3 (2022), §3.1 and §6.8. -/
def renormalizedDifference (Q₁ Q₂ : Fin d → ℝ) (V : Finset (Fin d)) (i : Fin d) : ℝ :=
  Q₁ i / (∑ j ∈ V, Q₁ j) - Q₂ i / (∑ j ∈ V, Q₂ j)

/-- **Discard set.** Among the indices in `V`, discard exactly those whose renormalized
difference has a sign different from the midpoint median's sign. The median counts one value
per index, including ties; it averages the two middle values for even size and is zero for an
empty multiset. Zero is a separate sign.

Source: S. Wang, arXiv:2101.08765v3 (2022), §3.1, noiseless procedure. -/
def discarded (Q₁ Q₂ : Fin d → ℝ) (V : Finset (Fin d)) : Finset (Fin d) :=
  let m := (V.val.map (renormalizedDifference Q₁ Q₂ V)).midpointMedian
  V.filter fun i ↦ SignType.sign (renormalizedDifference Q₁ Q₂ V i) ≠ SignType.sign m

/-- **State after `t` updates.** The initial pair of discarded and surviving indices is
`(∅, univ)`. Each update replaces `(U, V)` by `(U ∪ W, V ∖ W)`, where `W` is the discard set
computed on `V` for `Q₁` and `Q₂`. An empty discard leaves the pair unchanged.

Source: S. Wang, arXiv:2101.08765v3 (2022), §3.1, noiseless procedure. -/
def recoveryState (Q₁ Q₂ : Fin d → ℝ) : ℕ → Finset (Fin d) × Finset (Fin d)
  | 0 => (∅, Finset.univ)
  | t + 1 =>
    let (U, V) := recoveryState Q₁ Q₂ t
    let W := discarded Q₁ Q₂ V
    (U ∪ W, V \ W)

/-- **Noiseless median-sign recovery.** Let `Q₁` and `Q₂` be nonnegative real vectors of
length `d`, each summing to one, with `0 < Q₁ i + Q₂ i` at every index. Suppose `I₀` is a
reference set (some `b > 0` satisfies `Q₁ i = b * Q₂ i` throughout `I₀`) of maximum cardinality
among all reference sets, and `d < 2 * I₀.card`. Write `I₁` for its complement. There is a first
round `t` with empty discard: every earlier discard is nonempty, `t + 1 ≤ I₁.card + 1`, and at
`t` the surviving set is `I₀` and the accumulated discard set is `I₁`. The bound counts the
final empty check.

Source: S. Wang, arXiv:2101.08765v3 (2022), §3.1, Theorem 1; proof in §6.8. -/
theorem_wanted noiseless_median_sign_recovery (Q₁ Q₂ : Fin d → ℝ) (I₀ : Finset (Fin d))
    (h₁ : ∀ i, 0 ≤ Q₁ i) (h₂ : ∀ i, 0 ≤ Q₂ i) (hs₁ : ∑ i, Q₁ i = 1) (hs₂ : ∑ i, Q₂ i = 1)
    (hpos : ∀ i, 0 < Q₁ i + Q₂ i) (href : IsReferenceSet Q₁ Q₂ I₀)
    (hmax : ∀ J, IsReferenceSet Q₁ Q₂ J → J.card ≤ I₀.card) (hmajority : d < 2 * I₀.card) :
    let I₁ := Finset.univ \ I₀
    ∃ t : ℕ, (∀ s < t, (discarded Q₁ Q₂ (recoveryState Q₁ Q₂ s).2).Nonempty) ∧
      discarded Q₁ Q₂ (recoveryState Q₁ Q₂ t).2 = ∅ ∧ t + 1 ≤ I₁.card + 1 ∧
      (recoveryState Q₁ Q₂ t).2 = I₀ ∧ (recoveryState Q₁ Q₂ t).1 = I₁

end WantedExt.Biology.IterativeMedianSignRecovery

end

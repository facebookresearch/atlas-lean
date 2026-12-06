/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.Superspreading
public import MathlibExt.Probability.Distributions.BinomialThinning
public import MathlibExt.Probability.Distributions.ZeroReplacement

/-!
# Under-counting of negative-binomial offspring counts

Let the number `X` of secondary cases caused by an infected individual be negative binomial with
mean `m ≥ 0` and dispersion `k > 0` (`nbOffspring m k`). Lloyd-Smith (2007) considers two ways in
which surveillance under-counts it. Under uniform under-counting each secondary case is missed
independently with probability `p_u`, and the recorded count `X - D`, with
`D ∣ X ~ Binomial(X, p_u)`, is negative binomial with mean `(1 - p_u) m` and the same dispersion
`k`. Under zero replacement each zero is overlooked with probability `p_z < 1` and replaced by a
fresh draw, until a value is retained; the retained value has a zero-deflated law, which for
`m > 0` and `p_z > 0` is no negative binomial law with dispersion `k`.

## Main results

* `uniformUnderCounting_and_zeroReplacement_nbOffspring`: both statements, with the masses of the
  zero-deflated law and the case `m = 0`.

## Implementation notes

Uniform under-counting is `ProbabilityTheory.map_sub_compProd_binomialKernel` followed by
`ProbabilityTheory.binomialThinning_negBinomialMeasure`; zero replacement is
`ProbabilityTheory.zeroReplacement`, whose masses and negative-binomial cases are proved in
`MathlibExt.Probability.Distributions.ZeroReplacement`.

## References

* J. O. Lloyd-Smith, *Maximum likelihood estimation of the negative binomial dispersion parameter
  for highly overdispersed data, with applications to infectious diseases*, PLoS ONE 2(2) (2007)
  e180, <https://doi.org/10.1371/journal.pone.0000180>, Methods, sections 2.1.2 and 2.1.3, and the
  Discussion's paragraph on uniform under-counting.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory unitInterval
open MathlibExt.Biology.Epidemiology.Superspreading

namespace Domains.Biology.Epidemiology.NegativeBinomialUnderCounting

/-- **Binomial thinning preserves negative-binomial dispersion; zero replacement does not when
`m > 0` and `p_z > 0`.** Let `X` be negative binomial with mean `m ≥ 0` and dispersion `k > 0`
(`nbOffspring m k`, with probabilities `πₓ = nbPmf m k x`), and let `p_u, p_z ∈ [0, 1]` with
`p_z < 1`. Then:

1. if each of the `X` events is missed independently with probability `p_u`, that is
   `D ∣ X ~ Binomial(X, p_u)`, the recorded count `Y = X - D` is negative binomial with mean
   `(1 - p_u) m` and dispersion `k` (the image of the joint law of `(X, D)` under
   `(x, d) ↦ x - d` is `nbOffspring ((1 - p_u) m) k`);
2. if each zero is overlooked with probability `p_z` and replaced by a fresh draw of `X`, until a
   value is retained (`zeroReplacement`), the retained value `Y'` has
   `P(Y' = 0) = (1 - p_z) π₀ / (1 - p_z π₀)`;
3. and `P(Y' = x) = πₓ / (1 - p_z π₀)` for every `x ≥ 1`;
4. if `m > 0` and `p_z > 0`, the law of `Y'` is not negative binomial with dispersion `k`, for any
   mean `m' ≥ 0`;
5. if `m = 0`, zero replacement leaves the law of `X`, negative binomial with mean `0`, unchanged.

The source's version: Lloyd-Smith states part 1, "the resulting distribution is NB with parameters
`(1 − p_u) m` and `k`", for data from which `dᵢ ∼ binomial(xᵢ, p_u)` is subtracted; for zero
replacement he describes the scheme and the upward bias it gives estimates of `k`, and states
neither the law of the retained value nor that it is not negative binomial with dispersion `k`.

Source: J. O. Lloyd-Smith, "Maximum likelihood estimation of the negative binomial dispersion
parameter for highly overdispersed data, with applications to infectious diseases", PLoS ONE 2(2)
(2007) e180 (the version read): Methods, sections 2.1.2 and 2.1.3, and the Discussion's paragraph
on uniform under-counting, which credits part 1 to Lloyd-Smith et al. (2005); parts 2 to 5 are
derived here. -/
theorem uniformUnderCounting_and_zeroReplacement_nbOffspring {m k : ℝ} (hm : 0 ≤ m) (hk : 0 < k)
    (pu pz : I) (hpz : (pz : ℝ) < 1) :
    (nbOffspring m k ⊗ₘ binomialKernel pu).map (fun x => x.1 - x.2) =
      nbOffspring ((1 - pu) * m) k ∧
    (zeroReplacement pz (nbOffspring m k)).real {0} =
      (1 - pz) * nbPmf m k 0 / (1 - pz * nbPmf m k 0) ∧
    (∀ x : ℕ, 1 ≤ x → (zeroReplacement pz (nbOffspring m k)).real {x} =
      nbPmf m k x / (1 - pz * nbPmf m k 0)) ∧
    (0 < m → 0 < (pz : ℝ) → ∀ m' : ℝ, 0 ≤ m' →
      zeroReplacement pz (nbOffspring m k) ≠ nbOffspring m' k) ∧
    (m = 0 → zeroReplacement pz (nbOffspring m k) = nbOffspring m k) := by
  have := isProbabilityMeasure_nbOffspring hk hm
  have hreal : ∀ x : ℕ, (nbOffspring m k).real {x} = nbPmf m k x := fun x => by
    rw [nbOffspring, negBinomialMeasure_real_singleton hk hm, nbPmf_eq_negBinomialReal]
  refine ⟨?_, ?_, fun x hx => ?_, fun hm0 hpz0 m' hm' => ?_, fun hm0 => ?_⟩
  · rw [map_sub_compProd_binomialKernel, nbOffspring, binomialThinning_negBinomialMeasure hk hm,
      unitInterval.coe_symm_eq, nbOffspring]
  · simp only [zeroReplacement_real_singleton pz _ hpz, ↓reduceIte, hreal]
  · simp only [zeroReplacement_real_singleton pz _ hpz, Nat.one_le_iff_ne_zero.1 hx, ↓reduceIte,
      hreal]
  · exact zeroReplacement_negBinomialMeasure_ne hk hm0 hpz0 hpz hm'
  · subst hm0
    exact zeroReplacement_negBinomialMeasure_zero hk hpz

end Domains.Biology.Epidemiology.NegativeBinomialUnderCounting

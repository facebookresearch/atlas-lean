/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.Matching.RuralHospitals

namespace MetaMathlibExt

@[expose] public section

open MathlibExt.GameTheory.Matching.RuralHospitals (MPrefsSingle WPrefsSingle IsStableSingle)

/-- **A stable rule that is strategy-proof for men is men-optimal.** Fix, in a finite
two-sided matching market with singles, the women's preference lists `wp` over the men.
Let `C` be a matching rule that assigns to every profile `mp` of men's lists a stable
matching `C mp`. If `C` is strategy-proof for every man — no man ever strictly prefers,
under his true lists, the partner he gets by unilaterally misreporting his lists — then
for every profile `mp`, every man weakly prefers `C mp` to every stable matching, so
`C mp` is the men-optimal stable matching.

Both sides are assumed finite, the source's standing hypothesis. Lists may be incomplete:
each side ranks remaining single (`none`) among the options. `a` before `b` in a list
means `a` is preferred, so weak preference of `x` to `y` is stated as `¬ lt y x`.

Source: Itai Ashlagi and Yannai A. Gonczarowski, *Stable matching mechanisms are not
obviously strategy-proof*, Journal of Economic Theory (2018), Section 2.3, Theorem 1
(attributed there to Gale and Sotomayor 1985 and Chen et al. 2016).
`https://doi.org/10.1016/j.jet.2018.07.001` -/
public theorem_wanted stable_strategyproof_for_men_is_men_optimal
    {M W : Type _} [Finite M] [Finite W]
    (wp : WPrefsSingle M W) (C : MPrefsSingle M W → (M ≃. W))
    (hC : ∀ mp : MPrefsSingle M W, IsStableSingle mp wp (C mp))
    (hSP : ∀ (m : M) (mp mp' : MPrefsSingle M W),
      (∀ m' : M, m' ≠ m → mp' m' = mp m') →
      ¬ (mp m).lt ((C mp') m) ((C mp) m)) :
    ∀ (mp : MPrefsSingle M W) (μ : M ≃. W),
      IsStableSingle mp wp μ → ∀ m : M, ¬ (mp m).lt (μ m) ((C mp) m)

end

end MetaMathlibExt

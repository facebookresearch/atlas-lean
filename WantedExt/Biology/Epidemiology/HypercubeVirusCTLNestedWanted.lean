/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.HypercubeVirusCTLNested

/-!
# The hypercube virus–CTL network: cycles and the nested reduction

The page's two theorems for the model of
`Domains.Biology.Epidemiology.HypercubeVirusCTLNested`: variants forming a cycle that spans
a subcube cannot all be positive at an equilibrium when their alternating sum of
reproduction numbers is nonzero, and under uniform escape costs with a strict
immunodominance hierarchy the surviving repertoire is the nested chain along the escape
path.

The first statement is the page's **correction** of the source: the source states the cycle
result for every simple `2^j`-cycle, but its proof treats the cycle as an embedded `Q_j`,
and the page exhibits an `8`-cycle of `Q_4` — `0000, 0100, 0110, 1110, 1111, 1011, 1001,
1000` — that admits an equilibrium with all eight variants positive although its alternating
sum is `2`. The statement below is therefore restricted to cycles spanning a subcube, which
is what the proof gives.

## References

* Cameron J. Browne and Hal L. Smith, "Dynamics of virus and immune response in multi-epitope
  network", *Journal of Mathematical Biology* 77 (2018), 1833–1870,
  <https://doi.org/10.1007/s00285-018-1224-z>; numbering as in arXiv:1705.01188v2, Section 5.
-/

open Finset Set

open WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted
open WantedExt.Biology.Epidemiology.VirusCTLSaturatedStabilityWanted.Params
open Domains.Biology.Epidemiology.HypercubeVirusCTLNested

@[expose] public section

namespace WantedExt.Biology.Epidemiology.HypercubeVirusCTLNestedWanted

/-- **No equilibrium carries a whole subcube cycle.** If the variants indexed around a cycle
spanning a subcube have a nonzero alternating sum of reproduction numbers, no equilibrium of
the hypercube network has all of them positive. In particular, since every `4`-cycle of the
hypercube spans a square face, four variants forming a square generically do not coexist.

This is the page's correction of the source, which states the result for every simple
`2^j`-cycle: the page's `8`-cycle of `Q_4` has alternating sum `2` and yet admits an
equilibrium with all eight variants positive, so the hypothesis that the cycle spans a
subcube cannot be dropped.

Source: C. J. Browne and H. L. Smith, "Dynamics of virus and immune response in multi-epitope
network", *Journal of Mathematical Biology* 77 (2018), 1833–1870,
https://doi.org/10.1007/s00285-018-1224-z, Section 5 (numbering as in arXiv:1705.01188v2),
as corrected by the page. -/
theorem_wanted not_positive_of_subcubeCycle {m n d : ℕ} {variant : Fin m → Variant n}
    (hvar : Function.Injective variant) {R : Fin m → ℝ} {a : Fin n → ℝ} {γ : Fin m → ℝ}
    {σ ρ : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (hP : (hypercubeParams variant R a γ σ ρ).Admissible)
    {free : Finset (Fin n)} {base : Variant n} {c : Fin (2 ^ d) → Variant n}
    (hc : IsSubcubeCycle d free base c) {idx : Fin (2 ^ d) → Fin m}
    (hidx : ∀ k, variant (idx k) = c k)
    (hsum : alternatingSum variant R idx ≠ 0)
    {e : State m n} (he : IsEquilibrium (hypercubeParams variant R a γ σ ρ) e)
    (hx : 0 < e.1) :
    ¬ ∀ k, 0 < e.2.1 (idx k)

/-- **Uniform costs give a nested network.** With a uniform escape cost and a strict
immunodominance hierarchy, index the escape path so that variant `i` has escaped the `i`
most dominant responses. Let `k` be the largest index whose reproduction number exceeds its
threshold. Then the first `k` variants and the first `k` responses persist uniformly, the
next variant persists exactly when its reproduction number exceeds the `k`-th threshold, and
every other population vanishes — in particular every variant off the escape path.

Source: C. J. Browne and H. L. Smith, "Dynamics of virus and immune response in multi-epitope
network", *Journal of Mathematical Biology* 77 (2018), 1833–1870,
https://doi.org/10.1007/s00285-018-1224-z, Section 5, the uniform-cost theorem (numbering as
in arXiv:1705.01188v2). -/
theorem_wanted tendsto_zero_of_uniformCost {m n : ℕ} (hn : 0 < n) {variant : Fin m → Variant n}
    (hvar : Function.Injective variant) {R : Fin m → ℝ} {a : Fin n → ℝ} {γ : Fin m → ℝ}
    {σ ρ : Fin n → ℝ} (ha : ∀ j, 0 < a j)
    (hP : (hypercubeParams variant R a γ σ ρ).Admissible)
    {f R₁ : ℝ} (hcost : IsUniformCost variant R f R₁)
    (hhier : IsStrictHierarchy fun j => immunodominanceThreshold a ρ j)
    {path : ℕ → Fin m} (hpath : ∀ i ≤ n, variant (path i) = nestedVariant n i)
    {s Rpath : ℕ → ℝ}
    (hs : ∀ i : Fin n, s (i + 1) = immunodominanceThreshold a ρ i) (hs0 : s 0 = 0)
    (hRpath : ∀ i ≤ n, Rpath i = R (path i))
    {k : ℕ} (hk : k ≤ n) (hkgt : threshold s Rpath k < Rpath k)
    (hkmax : ∀ l, k < l → l ≤ n → Rpath l ≤ threshold s Rpath l)
    {x : ℝ → State m n} (hx : IsSolution (hypercubeParams variant R a γ σ ρ) x)
    (hpos : ∀ t, Positive (x t)) :
    (∃ ε > 0, ∀ i < k, ∀ j : Fin n, (j : ℕ) < k →
        ε ≤ Filter.liminf (fun t => (x t).2.1 (path (i + 1))) Filter.atTop ∧
        ε ≤ Filter.liminf (fun t => (x t).2.2 j) Filter.atTop) ∧
      ((threshold s Rpath k < Rpath (k + 1) ∧ k + 1 ≤ n) →
        ∃ ε > 0, ε ≤ Filter.liminf (fun t => (x t).2.1 (path (k + 1))) Filter.atTop) ∧
      (∀ i : Fin m, (∀ l ≤ k, i ≠ path (l + 1)) → i ≠ path (k + 1) →
        Filter.Tendsto (fun t => (x t).2.1 i) Filter.atTop (nhds 0)) ∧
      ∀ j : Fin n, k ≤ (j : ℕ) →
        Filter.Tendsto (fun t => (x t).2.2 j) Filter.atTop (nhds 0)

end WantedExt.Biology.Epidemiology.HypercubeVirusCTLNestedWanted

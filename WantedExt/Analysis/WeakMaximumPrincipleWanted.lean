/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.NondivergenceFormElliptic
public import Mathlib.Topology.Order.Compact

@[expose] public section

namespace MathlibExt.Analysis.WeakMaximumPrincipleWanted

open Set
open scoped ContDiff
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NondivergenceFormElliptic (IsUniformlyElliptic)

/-- **Weak maximum principle for nondivergence-form uniformly elliptic operators.**
Let `U ⊆ ℝⁿ` be a nonempty bounded open set, with `n > 0`, and let
`L u = -∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u` be uniformly elliptic on `U`, with continuous
bounded coefficients. If `u ∈ C²(U) ∩ C(closure U)` and `L u ≤ 0` on `U`, then:
(1) when `c = 0` on `U`, `u` attains its maximum over `closure U` on `frontier U`;
(2) when `c ≥ 0` on `U`, every value of `u` on `closure U` is at most the attained boundary
maximum of `u⁺(x) = max (u x) 0`.
The nonemptiness and positive dimension assumptions ensure that the boundary maxima exist.

Source: L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §6.4.1,
Theorems 1 and 2, pp. 344–346, https://doi.org/10.1090/gsm/019.

Source: D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
Springer, 2001, §3.1, Theorem 3.1 and Corollary 3.2, pp. 32–33,
https://doi.org/10.1007/978-3-642-61798-0. -/
theorem_wanted weak_maximum_principle {n : ℕ} (hn : 0 < n) {U : Set (E n)}
    (hUb : Bornology.IsBounded U) (hne : U.Nonempty)
    (a : Fin n → Fin n → E n → ℝ) (b : Fin n → E n → ℝ) (c : E n → ℝ)
    (θ : ℝ) (L : (E n → ℝ) → E n → ℝ)
    (hL : IsUniformlyElliptic n U a b c θ L)
    (ha_cont : ∀ i j, ContinuousOn (a i j) U)
    (ha_bdd : ∀ i j, ∃ M : ℝ, ∀ x ∈ U, |a i j x| ≤ M)
    (hb_cont : ∀ i, ContinuousOn (b i) U)
    (hb_bdd : ∀ i, ∃ M : ℝ, ∀ x ∈ U, |b i x| ≤ M)
    (hc_cont : ContinuousOn c U) (hc_bdd : ∃ M : ℝ, ∀ x ∈ U, |c x| ≤ M)
    (u : E n → ℝ) (hu_C2 : ContDiffOn ℝ 2 u U)
    (hu_cont : ContinuousOn u (closure U)) (hLu : ∀ x ∈ U, L u x ≤ 0) :
    ((∀ x ∈ U, c x = 0) → ∃ y ∈ frontier U, IsMaxOn u (closure U) y) ∧
      ((∀ x ∈ U, 0 ≤ c x) →
        ∃ y ∈ frontier U, IsMaxOn (fun x => max (u x) 0) (frontier U) y ∧
          ∀ x ∈ closure U, u x ≤ max (u y) 0)

end MathlibExt.Analysis.WeakMaximumPrincipleWanted

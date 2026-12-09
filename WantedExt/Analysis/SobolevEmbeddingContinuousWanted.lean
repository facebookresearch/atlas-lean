/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain

/-!
# Sobolev embedding into continuous functions on bounded Lipschitz domains

In the supercritical regime, every Sobolev function on a bounded Lipschitz domain agrees almost
everywhere with a unique continuous function on the closure, and its `L^∞` norm is the maximum of
that representative, bounded by a multiple of the Sobolev norm.
-/

public section

namespace WantedExt.Analysis.SobolevEmbeddingContinuousWanted

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev (MemSobolevOn sobolevNorm)
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain (IsBoundedLipschitzDomain)

/-- **Sobolev embedding into continuous functions on bounded Lipschitz domains.** Let `d ≥ 1`,
`D ⊆ ℝᵈ` be a nonempty bounded Lipschitz domain (`IsBoundedLipschitzDomain`, hence open and
bounded, plus `D.Nonempty`, since on the empty domain the supremum `0` is not a maximum),
`1 ≤ p ≤ ∞` and `s ≥ 1` an integer with `s > d / p` when `1 < p` and `s ≥ d` when `p = 1`.
Then every `u ∈ W^{s,p}(D)` (`MemSobolevOn`) agrees almost everywhere on `D` with a unique
continuous function on `closure D`, and there is a constant `C = C(d, s, p, D) > 0` with
`‖u‖_{L^∞(D)} = max_{x ∈ closure D} |u x| ≤ C * ‖u‖_{W^{s,p}(D)}` for all `u ∈ W^{s,p}(D)`
(`eLpNorm` at `⊤` and `sobolevNorm`). The maximum is stated as the supremum over `closure D`;
it is attained since `closure D` is compact and nonempty and the representative is continuous.
The bound `p ≤ ∞` is automatic for `p : ℝ≥0∞`. On the interior of a nondegenerate reference
simplex `T̂` with `d ∈ {1, 2, 3}`, the instance `p = 2`, `s = 2` gives `H²(T̂) ↪ C⁰(T̂)`.

Source: S. C. Brenner and L. R. Scott, _The Mathematical Theory of Finite Element Methods_, 3rd
ed., Springer, 2008 (https://doi.org/10.1007/978-0-387-75934-0), Chapter 1, Section 1.4
(Sobolev's Inequality), p. 32, and Chapter 4, Section 4.3, pp. 101–104. -/
theorem_wanted sobolev_embedding_continuous
    (d : ℕ) (hd : 1 ≤ d)
    (D : Set (E d)) (hD : IsBoundedLipschitzDomain D) (hDne : D.Nonempty)
    (p : ℝ≥0∞) (hp : 1 ≤ p)
    (s : ℕ) (hs : 1 ≤ s)
    (hreg : (p = 1 ∧ d ≤ s) ∨ (1 < p ∧ (d : ℝ≥0∞) / p < s)) :
    (∀ u : E d → ℝ, MemSobolevOn s p D u →
      ∃! c : C(closure D, ℝ),
        ∀ᵐ x ∂(volume.restrict D), ∀ hx : x ∈ closure D, c ⟨x, hx⟩ = u x) ∧
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
      (∀ (u : E d → ℝ) (hu : MemSobolevOn s p D u) (c : C(closure D, ℝ))
        (_ : ∀ᵐ x ∂(volume.restrict D), ∀ hx : x ∈ closure D, c ⟨x, hx⟩ = u x),
        eLpNorm u ⊤ (volume.restrict D) = ⨆ x : closure D, (‖c x‖₊ : ℝ≥0∞)) ∧
      ∀ (u : E d → ℝ) (_ : MemSobolevOn s p D u),
        eLpNorm u ⊤ (volume.restrict D) ≤ C * sobolevNorm s p D u

end WantedExt.Analysis.SobolevEmbeddingContinuousWanted

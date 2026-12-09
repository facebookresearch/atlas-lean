/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.CylinderSobolev
public import Mathlib.Data.Set.Countable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Basic

/-!
# Completeness of Sobolev spaces on open domains

For an open set `U ⊆ ℝⁿ`, the Sobolev space `W^{k,p}(U)` with its standard norm is a Banach
space: every Cauchy sequence converges, with each weak derivative converging in `L^p(U)` to the
weak derivative of the limit. For `p = 2`, `H^k(U) = W^{k,2}(U)` is a Hilbert space under the sum
of the `L²` inner products of the weak derivatives; for `1 < p < ∞`, `W^{k,p}(U)` is reflexive
and separable.
-/

@[expose] public section

namespace WantedExt.Analysis.SobolevCompletenessWanted

open MeasureTheory Filter Topology Set
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.CylinderSobolev
  (MemSobolevOn sobolevNorm IsWeakDerivOn multiIndices weakDerivNorm)

noncomputable def sobolevInnerSum {n : ℕ} (k : ℕ) (U : Set (E n))
    (Gu Gv : (Fin n → ℕ) → E n → ℝ) : ℝ :=
  ∑ α ∈ multiIndices n k, ∫ x in U, Gu α x * Gv α x

noncomputable def sobolevNormDisplayed {n : ℕ} (k : ℕ) (p : ℝ≥0∞) (U : Set (E n))
    (f : E n → ℝ) : ℝ≥0∞ :=
  if p = ⊤ then ⨆ α ∈ multiIndices n k, weakDerivNorm U p α f
  else (∑ α ∈ multiIndices n k, weakDerivNorm U p α f ^ p.toReal) ^ (1 / p.toReal : ℝ)

/-- **Completeness of Sobolev spaces on open domains.** Let `U ⊆ ℝⁿ` be open, `k ≥ 0` and
`1 ≤ p ≤ ∞`. Then `W^{k,p}(U)` (`MemSobolevOn`) with the equivalent norm
`‖u‖ = (∑_{|α| ≤ k} ‖D^α u‖_{L^p(U)}^p)^{1/p}` for `p < ∞` and
`max_{|α| ≤ k} ‖D^α u‖_{L^∞(U)}` for `p = ∞` (`sobolevNormDisplayed`, built from the `L^p`
norms `weakDerivNorm` of the weak derivatives) is a Banach space: every Cauchy sequence `uₘ`
has weak derivatives converging in `L^p(U)` to the weak derivatives of a limit `u`, and
`‖uₘ - u‖_{W^{k,p}(U)} → 0`. For `p = 2`, the inner product
`(u, v) = ∑_{|α| ≤ k} ∫_U D^α u D^α v` (`sobolevInnerSum`, well defined on weak-derivative
representatives) induces the displayed `W^{k,2}(U)` norm and makes `H^k(U) = W^{k,2}(U)` a
complete inner-product space. For `1 < p < ∞`, `W^{k,p}(U)` is reflexive (bounded sequences
have weakly convergent subsequences) and separable (countable dense subset in the Sobolev
norm), by isometric embedding into a finite product of `L^p(U)` spaces.

This is Theorem 2 of Section 5.2.3 (p. 262) of L. C. Evans, *Partial Differential Equations*,
2nd ed., AMS (2010) (https://doi.org/10.1090/gsm/019), and Proposition 9.1 (p. 264) with the
higher-order spaces `W^{m,p}` (p. 270) of Section 9.1 of H. Brezis, *Functional Analysis,
Sobolev Spaces and Partial Differential Equations*, Springer (2011)
(https://doi.org/10.1007/978-0-387-70914-7). Membership is `MemSobolevOn` (finiteness of the
imported sum norm `sobolevNorm`, after Brezis Section 9.1); every Cauchy, convergence, density
and boundedness claim uses the displayed norm, which is equivalent to the sum norm (finite for
the same functions), so Cauchy sequences and limits coincide under either. -/
theorem_wanted sobolev_complete {n k : ℕ} {U : Set (E n)} (hU : IsOpen U)
    (p : ℝ≥0∞) (hp : 1 ≤ p) :
    (∀ u : ℕ → E n → ℝ, (∀ m, MemSobolevOn k p U (u m)) →
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m₁ m₂, N ≤ m₁ → N ≤ m₂ →
        sobolevNormDisplayed k p U (u m₁ - u m₂) < ε) →
      ∃ (G : ℕ → (Fin n → ℕ) → E n → ℝ) (u_lim : E n → ℝ),
        (∀ m α, α ∈ multiIndices n k →
          MemLp (G m α) p (volume.restrict U) ∧ IsWeakDerivOn U α (u m) (G m α)) ∧
        MemSobolevOn k p U u_lim ∧
        (∃ Uα : (Fin n → ℕ) → E n → ℝ,
          (∀ α ∈ multiIndices n k, MemLp (Uα α) p (volume.restrict U)) ∧
          (∀ α ∈ multiIndices n k,
            Tendsto (fun m => eLpNorm (G m α - Uα α) p (volume.restrict U))
              atTop (𝓝 0)) ∧
          u_lim = Uα 0 ∧
          ∀ α ∈ multiIndices n k, IsWeakDerivOn U α u_lim (Uα α)) ∧
        Tendsto (fun m => sobolevNormDisplayed k p U (u m - u_lim)) atTop (𝓝 0)) ∧
    (p = 2 →
      (∀ (u v : E n → ℝ), MemSobolevOn k 2 U u → MemSobolevOn k 2 U v →
        ∀ (Gu Gv Hu Hv : (Fin n → ℕ) → E n → ℝ),
          (∀ α ∈ multiIndices n k,
            MemLp (Gu α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α u (Gu α)) →
          (∀ α ∈ multiIndices n k,
            MemLp (Gv α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α v (Gv α)) →
          (∀ α ∈ multiIndices n k,
            MemLp (Hu α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α u (Hu α)) →
          (∀ α ∈ multiIndices n k,
            MemLp (Hv α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α v (Hv α)) →
          (∀ α ∈ multiIndices n k,
            Integrable (fun x => Gu α x * Gv α x) (volume.restrict U)) ∧
          sobolevInnerSum k U Gu Gv = sobolevInnerSum k U Hu Hv) ∧
      (∀ (u : E n → ℝ), MemSobolevOn k 2 U u →
        ∀ Gu : (Fin n → ℕ) → E n → ℝ,
          (∀ α ∈ multiIndices n k,
            MemLp (Gu α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α u (Gu α)) →
          ENNReal.ofReal (sobolevInnerSum k U Gu Gu) =
              sobolevNormDisplayed k 2 U u ^ (2 : ℝ) ∧
            sobolevNormDisplayed k 2 U u ^ (2 : ℝ) =
              ∑ α ∈ multiIndices n k, weakDerivNorm U 2 α u ^ (2 : ℝ)) ∧
      (∀ (u : E n → ℝ), MemSobolevOn k 2 U u →
        ∀ Gu : (Fin n → ℕ) → E n → ℝ,
          (∀ α ∈ multiIndices n k,
            MemLp (Gu α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α u (Gu α)) →
          sobolevInnerSum k U Gu Gu = 0 → u =ᵐ[volume.restrict U] 0) ∧
      ∀ u : ℕ → E n → ℝ, (∀ m, MemSobolevOn k 2 U (u m)) →
        ∀ G : ℕ → (Fin n → ℕ) → E n → ℝ,
          (∀ m α, α ∈ multiIndices n k →
            MemLp (G m α) 2 (volume.restrict U) ∧ IsWeakDerivOn U α (u m) (G m α)) →
          (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m₁ m₂, N ≤ m₁ → N ≤ m₂ →
            sobolevInnerSum k U (fun α => G m₁ α - G m₂ α)
              (fun α => G m₁ α - G m₂ α) < ε) →
          ∃ (u_lim : E n → ℝ) (G_lim : (Fin n → ℕ) → E n → ℝ),
            MemSobolevOn k 2 U u_lim ∧
            (∀ α ∈ multiIndices n k,
              MemLp (G_lim α) 2 (volume.restrict U) ∧
              IsWeakDerivOn U α u_lim (G_lim α)) ∧
            Tendsto
              (fun m => sobolevInnerSum k U (fun α => G m α - G_lim α)
                (fun α => G m α - G_lim α))
              atTop (𝓝 0)) ∧
    (1 < p → p < ⊤ →
      (∃ S : Set (E n → ℝ), S.Countable ∧ (∀ f ∈ S, MemSobolevOn k p U f) ∧
        ∀ f, MemSobolevOn k p U f → ∀ ε : ℝ≥0∞, 0 < ε →
          ∃ g ∈ S, sobolevNormDisplayed k p U (f - g) < ε) ∧
      ∀ u : ℕ → E n → ℝ, (∀ m, MemSobolevOn k p U (u m)) →
        (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ m, sobolevNormDisplayed k p U (u m) ≤ C) →
        ∃ (ns : ℕ → ℕ) (u_lim : E n → ℝ), StrictMono ns ∧
          MemSobolevOn k p U u_lim ∧
          ∀ φ : (E n → ℝ) → ℝ,
            (∀ f g, MemSobolevOn k p U f → MemSobolevOn k p U g →
              φ (f + g) = φ f + φ g) →
            (∀ c : ℝ, ∀ f, MemSobolevOn k p U f → φ (c • f) = c * φ f) →
            (∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ f, MemSobolevOn k p U f →
              ENNReal.ofReal |φ f| ≤ C * sobolevNormDisplayed k p U f) →
            Tendsto (fun j => φ (u (ns j))) atTop (𝓝 (φ u_lim)))

end WantedExt.Analysis.SobolevCompletenessWanted

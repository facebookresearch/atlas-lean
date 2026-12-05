/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Distortion of optimal t-SNE embeddings of the discrete circle

We identify the Euclidean plane with `ℂ`, with its Euclidean distance. The indices of the
regular `n`-gon run from `0` to `n - 1`; rotating the indexing does not change the objective.
The symmetric neighborhood consists of the `k` closest points on either side. For large `n`
a positive bounded `k` is strictly below `n/2`, so the two sides do not overlap.

Source: R. Ma, X. Li, J. Hu and B. Yu, *Uncovering smooth structures in single-cell data
with neighbor embeddings guided by predictability-computability-stability*, Patterns (2026),
Theorem 1, equations (1)–(3), doi:10.1016/j.patter.2026.101621. See also Theorem 4.1 and
equations (4.1)–(4.3) in arXiv:2506.22228v1.
-/

@[expose] public section

open Filter

namespace WantedExt.Statistics.CircleEmbedding

private noncomputable def circlePoint {n : ℕ} (i : Fin n) : ℂ :=
  let θ := 2 * Real.pi * i.val / n
  ⟨Real.cos θ, Real.sin θ⟩

private def cyclicSeparation {n : ℕ} (i j : Fin n) : ℕ :=
  let gap := max i.val j.val - min i.val j.val
  min gap (n - gap)

private noncomputable def studentWeight (x y : ℂ) : ℝ := (1 + dist x y ^ 2)⁻¹

private noncomputable def objective {n : ℕ} (k : ℕ) (y : Fin n → ℂ) : ℝ :=
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p => p.1 ≠ p.2
  let z := ∑ p ∈ pairs, studentWeight (y p.1) (y p.2)
  ∑ p ∈ pairs, if cyclicSeparation p.1 p.2 ≤ k then
    (2 * (n : ℝ) * k)⁻¹ * Real.log (studentWeight (y p.1) (y p.2) / z) else 0

/-- For globally optimal planar t-SNE embeddings of successively finer regular polygons,
with bounded positive cyclic neighborhood size, any bilipschitz distortion bound at scale
`n ^ τ` tends to infinity when `0 < τ < 1`. Both the optimality and the power-law scale are
hypotheses: the assertion does not concern arbitrary embeddings or arbitrary curves. -/
theorem_wanted optimalCircle_distortion_tendsto_atTop
    (k : ℕ → ℕ) (y : (n : ℕ) → Fin n → ℂ) (L : ℕ → ℝ) (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 1)
    (hk : ∃ K : ℕ, ∀ᶠ n in atTop, 0 < k n ∧ k n ≤ K)
    (hopt : ∀ᶠ n in atTop, ∀ z : Fin n → ℂ, objective (k n) z ≤ objective (k n) (y n))
    (hbilip : ∀ᶠ n in atTop, 1 ≤ L n ∧ ∀ i j : Fin n, i ≠ j →
      (n : ℝ) ^ τ * dist (circlePoint i) (circlePoint j) ≤ dist (y n i) (y n j) ∧
      dist (y n i) (y n j) ≤ (n : ℝ) ^ τ * L n * dist (circlePoint i) (circlePoint j)) :
    Tendsto L atTop atTop

end WantedExt.Statistics.CircleEmbedding

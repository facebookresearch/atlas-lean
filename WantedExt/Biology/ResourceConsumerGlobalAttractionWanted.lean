/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.ReplicatorLotkaVolterra
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Global attraction in logistic resource–consumer systems -/

@[expose] public section

namespace WantedExt.Biology.ResourceConsumerGlobalAttractionWanted

open Filter Topology
open MathlibExt.Biology.Dynamics.ReplicatorLotkaVolterra

/-- The growth-rate vector of the resource–consumer system: `r` for the resource (coordinate
`none`) and `-μ i` for consumer `i` (coordinate `some i`). -/
noncomputable def growth {n : ℕ} (r : ℝ) (μ : Fin n → ℝ) : Option (Fin n) → ℝ
  | none => r
  | some i => -μ i

/-- The `(n+1)×(n+1)` interaction matrix of the resource–consumer system, indexed by the
resource `none` and the consumers `some i`: resource–resource entry `-r / K` (logistic
self-limitation), resource–consumer entries `-q j` (capture), consumer–resource entries
`c i * q i` (conversion) and consumer–consumer entries `-M i j` (interference competition). -/
noncomputable def interaction {n : ℕ} (r K : ℝ) (q c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Option (Fin n)) (Option (Fin n)) ℝ
  | none, none => -r / K
  | none, some j => -q j
  | some i, none => c i * q i
  | some i, some j => -M i j

/-- The efficiency-weighted symmetrization `L_c(M)`: diagonal entries `M i i / c i`
and off-diagonal entries `(M i j / c i + M j i / c j) / 2`. -/
noncomputable def weightedCompetition {n : ℕ} (c : Fin n → ℝ)
    (M : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = j then M i i / c i else (M i j / c i + M j i / c j) / 2

/-- For `r, K > 0`, positive `q i`, `c i` and `μ i`, and a competition matrix `M` with
nonnegative entries and positive diagonal, a strictly positive coexistence equilibrium attracts
the open positive orthant when the efficiency-weighted competition matrix is positive definite.
The resource is `z none = x` and consumers are `z (some i) = y_i`; the reused Lotka–Volterra
field gives `x' = x * (r * (1 - x / K) - ∑ j, q j * y_j)` and
`y_i' = y_i * (c i * q i * x - μ i - ∑ j, M i j * y_j)`.
Each positive initial state admits a solution on `[0, ∞)`, and every such solution converges
to the specified equilibrium. Derivatives at zero are taken within `[0, ∞)`.

The alternative criterion covers the two-consumer corollary: two distinct indices `i,j`
exhaust the consumer set and `(c j * M i j + c i * M j i) / 2` is strictly less than
`sqrt (c i * M i i * c j * M j j)`. For `n = 2`, take `i = 0` and `j = 1`.

Sources: B. S. Goh, "Global stability in many-species systems", The American Naturalist
111 (1977), 135–143, https://doi.org/10.1086/283144;
M. Clenet, F. Massol and J. Najim, "Impact of a block structure on the Lotka-Volterra model",
Peer Community Journal 4 (2024), e86, https://doi.org/10.24072/pcjournal.460,
preprint arXiv:2311.09470, Section 2 and Theorem 1,
https://doi.org/10.48550/arXiv.2311.09470. -/
theorem_wanted coexistence_attracts_positiveOrthant (n : ℕ) (r K : ℝ)
    (q c μ : Fin n → ℝ) (M : Matrix (Fin n) (Fin n) ℝ)
    (e : Option (Fin n) → ℝ) (hr : 0 < r) (hK : 0 < K)
    (hq : ∀ i, 0 < q i) (hc : ∀ i, 0 < c i) (hμ : ∀ i, 0 < μ i)
    (hM : ∀ i j, 0 ≤ M i j) (hMdiag : ∀ i, 0 < M i i)
    (he_pos : ∀ k, 0 < e k)
    (he : lvField (growth r μ) (interaction r K q c M) e = 0)
    (hcompetition : (weightedCompetition c M).PosDef ∨
      ∃ i j : Fin n, i ≠ j ∧ (∀ k, k = i ∨ k = j) ∧
        (c j * M i j + c i * M j i) / 2 < Real.sqrt (c i * M i i * c j * M j j)) :
    ∀ z₀ : Option (Fin n) → ℝ, (∀ k, 0 < z₀ k) →
      (∃ z : ℝ → Option (Fin n) → ℝ, z 0 = z₀ ∧
        IsIntegralCurveOn z (fun _ => lvField (growth r μ) (interaction r K q c M))
          (Set.Ici 0)) ∧
      ∀ z : ℝ → Option (Fin n) → ℝ, z 0 = z₀ →
        IsIntegralCurveOn z (fun _ => lvField (growth r μ) (interaction r K q c M))
          (Set.Ici 0) → Tendsto z atTop (𝓝 e)

end WantedExt.Biology.ResourceConsumerGlobalAttractionWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Instances.Real.Lemmas
public import MathlibExt.LinearAlgebra.Matrix.PrescribedMarginScaling

/-!
# Feasibility and convergence of prescribed-margin scaling

These statements specify both the table sequence and the products of coefficients used to
normalize each row and each column. The support condition cannot be replaced by entrywise
convergence of the table sequence.

See Idel, arXiv:1609.06349v1, Theorem 4.1, items 1, 2 and 5.
-/

@[expose] public section

open Filter Topology

namespace SinkhornMargins

variable {m n : ℕ}

/-- The alternating normalization is always defined, and the table and both accumulated factor
vectors converge, with strictly positive limiting factors. -/
def MarginScalingConverges (A : Matrix (Fin m) (Fin n) ℝ)
    (r : Fin m → ℝ) (c : Fin n → ℝ) : Prop :=
  MarginScalingDefined A r c ∧
    ∃ (B : Matrix (Fin m) (Fin n) ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ),
      (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
      Tendsto (marginScalingTable A r c) atTop (𝓝 B) ∧
      Tendsto (fun k => (marginScalingFactors A r c k).1) atTop (𝓝 a) ∧
      Tendsto (fun k => (marginScalingFactors A r c k).2) atTop (𝓝 b)

/-- A nonnegative rectangular kernel admits a positive scaling if its prescribed positive
margins are feasible on the same support. The converse is
`HasPositiveMarginScaling.hasSameSupportMargins`. -/
theorem_wanted HasSameSupportMargins.hasPositiveMarginScaling
    {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hm : 0 < m) (hn : 0 < n) (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (h : HasSameSupportMargins A r c) :
    HasPositiveMarginScaling A r c

/-- A feasible positive scaling implies convergence of the table and the accumulated factors
of the row-then-column normalization. -/
theorem_wanted HasPositiveMarginScaling.marginScalingConverges
    {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hm : 0 < m) (hn : 0 < n) (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (h : HasPositiveMarginScaling A r c) :
    MarginScalingConverges A r c

/-- Convergence with positive limiting products gives a positive scaling to the target margins. -/
theorem_wanted MarginScalingConverges.hasPositiveMarginScaling
    {A : Matrix (Fin m) (Fin n) ℝ} {r : Fin m → ℝ} {c : Fin n → ℝ}
    (hm : 0 < m) (hn : 0 < n) (hA : ∀ i j, 0 ≤ A i j)
    (hr : ∀ i, 0 < r i) (hc : ∀ j, 0 < c j) (h : MarginScalingConverges A r c) :
    HasPositiveMarginScaling A r c

/-- With unit margins this triangular table converges to the identity, which loses a nonzero
entry of the original support. -/
theorem_wanted marginScalingTable_upperTriangular_tendsto_one :
    Tendsto
      (marginScalingTable (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ)
        (fun _ => 1) (fun _ => 1))
      atTop (𝓝 1)

end SinkhornMargins

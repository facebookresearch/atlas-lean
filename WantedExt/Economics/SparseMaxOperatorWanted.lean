/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic

@[expose] public section

namespace WantedExt.Economics.SparseMaxOperatorWanted

open scoped BigOperators

noncomputable def actionShift (p n : ℕ) (HessAA : Matrix (Fin p) (Fin p) ℝ)
    (cross : Fin n → (Fin p → ℝ)) (i : Fin n) : Fin p → ℝ :=
  - HessAA⁻¹.mulVec (cross i)

noncomputable def inattentionMatrix (p n : ℕ) (HessAA : Matrix (Fin p) (Fin p) ℝ)
    (cross : Fin n → (Fin p → ℝ)) (σ : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j =>
    (- σ i j) * ∑ k, (actionShift p n HessAA cross i k) *
      (HessAA.mulVec (actionShift p n HessAA cross j) k)

noncomputable def attentionObjective (p n : ℕ) (HessAA : Matrix (Fin p) (Fin p) ℝ)
    (cross : Fin n → (Fin p → ℝ)) (σ : Matrix (Fin n) (Fin n) ℝ) (κ α : ℝ)
    (m : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i, ∑ j, (1 - m i) * inattentionMatrix p n HessAA cross σ i j *
    (1 - m j) +
    (if α = 0 then κ * ((Finset.univ.filter (fun i => m i ≠ 0)).card : ℝ)
     else κ * ∑ i, Real.rpow (m i) α)

/-- **Sparse max operator (without constraints).** Let actions be `a : Fin p → ℝ` and
parameters `x : Fin n → ℝ`, with utility `u a x` strictly concave in `a` for each `x`
(`h_concave`) and twice continuously differentiable near `(a_default, 0)` (`h_smooth`),
where the default action `a_default` maximizes `u · 0` (`h_default`). Derivatives are
taken at `(a_default, 0)`: `HessAA` is the action Hessian `u_{aa}` there, with entries
pinned (`hHessDef`) to the second partials of `u` in the action coordinates at
`(a_default, 0)`, assumed invertible (`hHess`), and `cross i` is the cross-partial vector
`u_{a x_i}` there, with entries pinned (`hCrossDef`) to the mixed action-parameter
partials at `(a_default, 0)`. Write `a_{x_i} = -HessAA⁻¹ (cross i)` (`actionShift`) for
how much a change in `x_i` should move the action. The agent views `x` as drawn from
`μ`, a probability measure (`hProb`) on parameters with integrable coordinates (`hInt1`)
and coordinate products (`hInt2`), mean zero (`hMean` : `∫ x, x i ∂μ = 0`); `σ` is its
second-moment matrix (`hSigma` : `σ i j = ∫ x, x i * x j ∂μ`). Write
`Λ i j = -(σ i j) * ∑ k, a_{x_i} k * (HessAA *ᵥ a_{x_j}) k`
(`inattentionMatrix`) for the cost-of-inattention factors, the quadratic form
`a_{x_i}^⊤ u_{aa} a_{x_j}` with the page's transpose. Fix `α ≥ 0` (`hα`) and `κ ≥ 0`
(`hκ`). The attention objective (`attentionObjective`) at `m : Fin n → ℝ` is
`(1/2) * ∑ i, ∑ j, (1 - m i) * Λ i j * (1 - m j)` plus the attention cost, which is
`κ` times the number of nonzero `m i` when `α = 0` and `κ * ∑ i, (m i)^α` (real power)
otherwise. Then `P m xs a us` holds iff `m ∈ [0,1]^n`, `m` minimizes the attention
objective over `[0,1]^n` (`IsMinOn`), `xs i = m i * x i` (sparse representation),
`a` maximizes `u · xs` (`IsMaxOn`, the sparse action `a^s = argmax_a u(a, x^s)`), and
`us = u a x` (resulting utility at the true `x`).

Source: X. Gabaix, "A sparsity-based model of bounded rationality", Quarterly Journal of
Economics 129(4) (2014), 1661–1710, https://doi.org/10.1093/qje/qju024, Section II (the
problem and default action) and Section II.A (equation (5), Definition 1 with (6)–(7)),
pp. 1669–1670. The source lets `a` and `x` have arbitrary dimensions and writes
`a_{x_i} u_{aa} a_{x_j}`; the page writes the quadratic form with a transpose and assumes
`u_{aa}` invertible. The convention for `α = 0` is the source's: "the case `α = 0`
corresponds to a fixed cost `κ` paid each time `m_i` is nonzero" (pp. 1669–1670). -/
def_wanted sparseMaxOperator (p n : ℕ)
    (u : (Fin p → ℝ) → (Fin n → ℝ) → ℝ)
    (a_default : Fin p → ℝ)
    (h_default : IsMaxOn (fun a => u a 0) Set.univ a_default)
    (h_concave : ∀ x, StrictConcaveOn ℝ Set.univ (fun a => u a x))
    (h_smooth : ∃ s : Set ((Fin p → ℝ) × (Fin n → ℝ)), IsOpen s ∧ (a_default, 0) ∈ s ∧
      ContDiffOn ℝ 2 (fun q => u q.1 q.2) s)
    (HessAA : Matrix (Fin p) (Fin p) ℝ)
    (hHessDef : ∀ k l, HessAA k l =
      fderiv ℝ (fun a => fderiv ℝ (fun a' => u a' 0) a (Pi.single l 1))
        a_default (Pi.single k 1))
    (hHess : IsUnit HessAA.det)
    (cross : Fin n → (Fin p → ℝ))
    (hCrossDef : ∀ i k, cross i k =
      fderiv ℝ (fun y => fderiv ℝ (fun a' => u a' y) a_default (Pi.single k 1))
        0 (Pi.single i 1))
    (μ : MeasureTheory.Measure (Fin n → ℝ))
    (hProb : MeasureTheory.IsProbabilityMeasure μ)
    (hInt1 : ∀ i, MeasureTheory.Integrable (fun x : Fin n → ℝ => x i) μ)
    (hInt2 : ∀ i j,
      MeasureTheory.Integrable (fun x : Fin n → ℝ => x i * x j) μ)
    (hMean : ∀ i, (∫ x, x i ∂μ) = 0)
    (σ : Matrix (Fin n) (Fin n) ℝ)
    (hSigma : ∀ i j, σ i j = ∫ x, x i * x j ∂μ)
    (α κ : ℝ) (hα : 0 ≤ α) (hκ : 0 ≤ κ)
    (x : Fin n → ℝ) :
    {P : (Fin n → ℝ) → (Fin n → ℝ) → (Fin p → ℝ) → ℝ → Prop //
      ∀ m xs a us, P m xs a us ↔
        (m ∈ Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) ∧
          IsMinOn (attentionObjective p n HessAA cross σ κ α)
            (Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1)) m ∧
          xs = (fun i => m i * x i) ∧
          IsMaxOn (fun a' => u a' xs) Set.univ a ∧
          us = u a x)}

end WantedExt.Economics.SparseMaxOperatorWanted

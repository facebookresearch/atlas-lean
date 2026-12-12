/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.ODE.Basic

@[expose] public section

namespace WantedExt.Biology.RibosomeFlowWanted

open Filter Set Topology
open scoped BigOperators

/-- The ribosome flow vector field: for occupancies `x₁, …, xₙ` and rates `λ₀, …, λₙ`
(`λ₀` the initiation rate, `λₙ` the exit rate), its component at site `k` is
`λ_{k-1} x_{k-1} (1 - x_k) - λ_k x_k (1 - x_{k+1})`, with boundary occupancies `x₀ = 1` and
`x_{n+1} = 0`, so the first site receives `λ₀ (1 - x₁)` and the last site loses `λₙ xₙ`.
Coordinate `i` of `x` and of the vector is site `i + 1`, and `rates j` is `λⱼ`. -/
noncomputable def vectorField (n : ℕ) (rates : Fin (n + 1) → ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i =>
    rates i.castSucc *
        (if i.val = 0 then 1 else
          x ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩) * (1 - x i) -
      rates i.succ * x i *
        (if hi : i.val + 1 < n then 1 - x ⟨i.val + 1, hi⟩ else 1)

/-- Protein production rate of a nonempty chain: for rates $\lambda_0, \dots, \lambda_n$
($\lambda_n$ the exit rate) and site occupancies $x_1, \dots, x_n$ (coordinate `i` is site $i + 1$),
the protein production rate is $R = \lambda_n x_n$. -/
noncomputable def translationRate (n : ℕ) (hn : 0 < n) (rates : Fin (n + 1) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  rates (Fin.last n) * x ⟨n - 1, Nat.sub_lt hn (by decide)⟩

/-- **The ribosome flow model has a globally attracting steady state.** For `n ≥ 2`
sites and strictly positive constant initiation, transition and exit rates, every initial
profile in the unit cube has a solution for all nonnegative time. The cube is invariant,
there is a unique equilibrium in it, that equilibrium is interior, and every forward
solution from the cube converges to it. The flow is non-expanding in the `ℓ₁` norm.
Consequently the steady-state profile and production rate depend only on the rates;
every such solution's production rate converges to `λₙ eₙ`.

The cube is the pointwise interval `Icc 0 1` in `Fin n → ℝ`. Derivatives in
`IsIntegralCurveOn` are taken within `[0, ∞)`, including the one-sided endpoint at zero.
The `ℓ₁` distance is the sum of coordinate absolute differences.

Sources: M. Margaliot, E. D. Sontag and T. Tuller, "Entrainment to periodic initiation
and transition rates in a computational model for gene translation", PLoS ONE 9 (2014)
e96039, Introduction, equation (1), Theorem 1 and inequality (2),
https://doi.org/10.1371/journal.pone.0096039;
M. Margaliot and T. Tuller, "Stability analysis of the ribosome flow model",
IEEE/ACM Transactions on Computational Biology and Bioinformatics 9 (2012) 1545–1552,
https://doi.org/10.1109/TCBB.2012.88. -/
theorem_wanted existsUnique_globallyAttracting_equilibrium (n : ℕ) (hn : 2 ≤ n)
    (rates : Fin (n + 1) → ℝ) (hrates : ∀ i, 0 < rates i) :
    let hn' : 0 < n := lt_of_lt_of_le (by decide) hn
    ∃ e : Fin n → ℝ,
      e ∈ interior (Icc 0 1) ∧ vectorField n rates e = 0 ∧
      (∀ q ∈ Icc 0 1, vectorField n rates q = 0 →
        q = e ∧ translationRate n hn' rates q = translationRate n hn' rates e) ∧
      (∀ a ∈ Icc (0 : Fin n → ℝ) 1, ∃ x : ℝ → Fin n → ℝ,
        x 0 = a ∧ IsIntegralCurveOn x (fun _ => vectorField n rates) (Ici 0)) ∧
      (∀ x : ℝ → Fin n → ℝ,
        IsIntegralCurveOn x (fun _ => vectorField n rates) (Ici 0) → x 0 ∈ Icc 0 1 →
          (∀ t ≥ 0, x t ∈ Icc 0 1) ∧ Tendsto x atTop (𝓝 e) ∧
            Tendsto (fun t => translationRate n hn' rates (x t)) atTop
              (𝓝 (translationRate n hn' rates e))) ∧
      (∀ x y : ℝ → Fin n → ℝ,
        IsIntegralCurveOn x (fun _ => vectorField n rates) (Ici 0) →
        IsIntegralCurveOn y (fun _ => vectorField n rates) (Ici 0) →
        x 0 ∈ Icc 0 1 → y 0 ∈ Icc 0 1 → ∀ t ≥ 0,
          (∑ i : Fin n, |x t i - y t i|) ≤ ∑ i : Fin n, |x 0 i - y 0 i|)

end WantedExt.Biology.RibosomeFlowWanted

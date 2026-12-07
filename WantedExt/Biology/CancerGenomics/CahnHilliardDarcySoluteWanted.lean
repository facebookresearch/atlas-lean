/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.CahnHilliardDarcySolute

/-!
# Existence of weak solutions of the Cahn–Hilliard–Darcy tumour model with solute transport

Garcke and Lam's existence theorems for the Cahn–Hilliard–Darcy system with a quasi-static
nutrient and solution-dependent source terms, whose data, assumptions and weak formulations are
defined in `Domains.Biology.CancerGenomics.CahnHilliardDarcySolute`: under Assumption 2.1 there
are weak solutions for the Dirichlet and the Robin closures of Darcy's law (Theorems 2.1 and 2.2),
and, when the potential also has a bounded second derivative, for the Neumann closure
(Theorem 2.3).

## References

* H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
  dependent source terms*, arXiv:1611.00234v2 (2018): Assumption 2.1, Definitions 2.1–2.3,
  Theorems 2.1–2.3.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.CahnHilliardDarcySoluteWanted

open Domains.Biology.CancerGenomics.CahnHilliardDarcySolute
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **Weak solutions of the Cahn–Hilliard–Darcy tumour model with solute transport.** Let `D` be
data of the model that satisfy Assumption 2.1 (`D.SatisfiesAssumption`): `d ∈ {2, 3}`; `Ω` is a
bounded `C³` domain; `a, T, A, B, χ, K > 0`; `g ∈ L²(Σ)` and `φ₀ ∈ H¹(Ω)`; the mobility `m` is
continuous with `0 < m₀ ≤ m ≤ m₁`; `h` is continuous with `0 ≤ h ≤ 1`; `Ψ ∈ C²(ℝ)` is
nonnegative with `Ψ(s) ≥ C₁ s² - C₂`, `|Ψ''(s)| ≤ C₃ (1 + |s|^r)` for some `r ∈ [0, 2]` and
`|Ψ'(s)| ≤ C₄ (1 + Ψ(s))` with positive constants `C₁, …, C₄`; and `b_v, b_φ, f_v, f_φ` are
bounded and continuous. Then:
1. there is a weak solution `(φ, μ, σ, v, q)` for the Dirichlet closure
   (`IsDirichletWeakSolution`);
2. there is a weak solution `(φ, μ, σ, v, p)` for the Robin closure (`IsRobinWeakSolution`);
3. if moreover `|Ψ''| ≤ C` on `ℝ` for some constant `C`, there is a weak solution
   `(φ, μ, σ, v, p)` for the Neumann closure (`IsNeumannWeakSolution`).

Source: H. Garcke, K. F. Lam, *On a Cahn–Hilliard–Darcy system for tumour growth with solution
dependent source terms*, arXiv:1611.00234v2 (2018), Theorems 2.1, 2.2 and 2.3. -/
public theorem_wanted exists_weakSolutions {d : ℕ} (D : Data d) (hD : D.SatisfiesAssumption) :
    (∃ (φ μ σ q : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ),
      D.IsDirichletWeakSolution φ μ σ q v) ∧
    (∃ (φ μ σ p : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ), D.IsRobinWeakSolution φ μ σ p v) ∧
    ((∃ C : ℝ, ∀ s, |deriv (deriv D.Ψ) s| ≤ C) →
      ∃ (φ μ σ p : ℝ → E d → ℝ) (v : Fin d → ℝ → E d → ℝ),
        D.IsNeumannWeakSolution φ μ σ p v)

end WantedExt.Biology.CancerGenomics.CahnHilliardDarcySoluteWanted

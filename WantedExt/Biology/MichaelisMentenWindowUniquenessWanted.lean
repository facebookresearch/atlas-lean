/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten.QSSAContract

/-! # Uniqueness of Michaelis–Menten solutions on a time window -/

@[expose] public section

namespace WantedExt.Biology.MichaelisMentenWindowUniquenessWanted

open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- Two Michaelis–Menten window solutions with the same total enzyme and initial substrate
and complex agree throughout the closed window `[0, t₁]`, including `t₁ = 0`. Rates, total
enzyme and initial concentrations are arbitrary real numbers.

In particular, a window solution agrees with any independently supplied global mass-action
solution having the same initial substrate and complex and initial total enzyme `e₀`:
`IsSolution.isSolutionOn` supplies the second window solution. This asserts no global existence.

Sources: G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies
in Mathematics 140, American Mathematical Society (2012), Theorem 2.2 and the opening uniqueness
argument of Section 2.6, pp. 38 and 50–51 in the author's preliminary version,
https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf.
Model: J. Eilertsen, S. Schnell and S. Walcher, "Rigorous estimates for the quasi-steady state
approximation of the Michaelis–Menten reaction mechanism at low enzyme concentrations",
Nonlinear Analysis: Real World Applications 78 (2024), 104088,
https://doi.org/10.1016/j.nonrwa.2024.104088; arXiv:2305.12602v2, Section 1, Eq. (1). -/
public theorem_wanted eq_of_initial (k₁ kb k₂ e₀ t₁ : ℝ) (ht₁ : 0 ≤ t₁)
    (s c s' c' : ℝ → ℝ)
    (h : IsSolutionOn k₁ kb k₂ e₀ t₁ s c)
    (h' : IsSolutionOn k₁ kb k₂ e₀ t₁ s' c')
    (hs : s 0 = s' 0) (hc : c 0 = c' 0) :
    ∀ t ∈ Set.Icc 0 t₁, s t = s' t ∧ c t = c' t

end WantedExt.Biology.MichaelisMentenWindowUniquenessWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.NonlinearDecompositionPrinciple

/-!
# Well-posedness of the decomposed compartmental system

For a `CompartmentalSystem` of
`Domains.Biology.Dynamics.NonlinearDecompositionPrinciple`:

* `exists_unique_decomposedSolution`: the decomposed system has a unique local solution through
  every initial time and storage (Theorem 3 of the preprint, by Picard's local existence and
  uniqueness theorem for the decomposed vector field, whose regularity is Proposition 2);
* `isSolution_unique`: the original system has at most one solution on an interval through a given
  initial point (the uniqueness the source uses in Theorem 4, item 2);
* `solution_eq_total`: the solution of the original system is the total storage `X̲(t) 1 + X(t) 1`
  of the decomposed solution (Theorem 4, item 2).

## References

* H. Coskun, *Nonlinear decomposition principle and fundamental matrix solutions for dynamic
  compartmental systems*, Discrete Contin. Dyn. Syst. Ser. B 24 (2019), 6553-6605,
  <https://doi.org/10.3934/dcdsb.2019155>; read as the arXiv copy 1811.11885 (latest version,
  updated September 2019), Section 2.3 (Theorems 3 and 4).
-/

@[expose] public section

namespace WantedExt.Biology.Dynamics.NonlinearDecompositionPrincipleWanted

open Set
open Domains.Biology.Dynamics.NonlinearDecompositionPrinciple

variable {n : ℕ} (S : CompartmentalSystem n)

/-- **Local existence and uniqueness for the decomposed system** (Theorem 3 of the preprint): for
every initial time `t₀ ∈ I` and storage `x₀ ∈ Ω` there is `r > 0` such that the decomposed system
has a solution on `(t₀ - r, t₀ + r) ⊆ I`, and any solution on an interval through `t₀` agrees with
it on the common part.

Source: Coskun (2019), Theorem 3, whose proof is Picard's theorem for the decomposed vector field
(regular by Proposition 2). The preprint writes "a positive integer `r > 0`". -/
theorem_wanted exists_unique_decomposedSolution {t₀ : ℝ} (ht₀ : t₀ ∈ S.I) {x₀ : State n}
    (hx₀ : x₀ ∈ S.Ω) :
    ∃ r > 0, Ioo (t₀ - r) (t₀ + r) ⊆ S.I ∧
      ∃ Y W : Fin n → ℝ → State n,
        IsDecomposedSolution S 1 1 t₀ x₀ (Ioo (t₀ - r) (t₀ + r)) Y W ∧
        ∀ (J' : Set ℝ), J'.OrdConnected → ∀ Y' W' : Fin n → ℝ → State n,
          IsDecomposedSolution S 1 1 t₀ x₀ J' Y' W' →
          ∀ t ∈ Ioo (t₀ - r) (t₀ + r) ∩ J', ∀ k, Y' k t = Y k t ∧ W' k t = W k t

/-- **Uniqueness for the original system**: two solutions of the compartmental system on intervals
through `t₀` with the same initial storage agree on the common part (Picard's theorem: the vector
field is continuous in `(t, x)` and continuously differentiable in `x`, so locally Lipschitz in
`x`).

Source: Coskun (2019), Section 2.1 (existence and uniqueness of the solutions of the governing
equations, equation (2)) and Theorem 4 (2). -/
theorem_wanted isSolution_unique {t₀ : ℝ} {x₀ : State n} {J J' : Set ℝ} (hJ : J.OrdConnected)
    (hJ' : J'.OrdConnected) {x x' : ℝ → State n} (hx : IsSolution S 1 t₀ x₀ J x)
    (hx' : IsSolution S 1 t₀ x₀ J' x') : ∀ t ∈ J ∩ J', x' t = x t

/-- **The solution of the original system is the total storage of the decomposed solution**
(Theorem 4, item 2 of the preprint): `x(t) = X̲(t) 1 + X(t) 1`. -/
theorem_wanted solution_eq_total {t₀ : ℝ} {x₀ : State n} {J : Set ℝ} (hJ : J.OrdConnected)
    {x : ℝ → State n} {Y W : Fin n → ℝ → State n} (hx : IsSolution S 1 t₀ x₀ J x)
    (hYW : IsDecomposedSolution S 1 1 t₀ x₀ J Y W) : ∀ t ∈ J, x t = total Y W t

end WantedExt.Biology.Dynamics.NonlinearDecompositionPrincipleWanted

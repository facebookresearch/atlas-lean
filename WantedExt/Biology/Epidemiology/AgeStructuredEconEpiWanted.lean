/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Epidemiology.AgeStructuredEconEpi

/-!
# Verification theorems for the age-structured SIR control problem with capital

Fabbri, Gozzi and Zanco prove verification theorems for the optimal control of the age-structured
SIR epidemic with capital accumulation of `Domains.Biology.Epidemiology.AgeStructuredEconEpi`, for
the infinite-horizon welfare `J₁` and the enlarged problem in which the state is only required to
stay in `H¹₊ × ℝ₊`. The statements below, for the data `T : Params.Setting P` of the semigroup of
`Ã` and the nonlinear terms, are:

* `value_le_of_isClassicalSolution`: a classical solution `v` of the HJB equation with the
  transversality condition `e^{-ρ T} v(x(T)) → 0` along the admissible trajectories bounds the
  value function, `V₁¹ ≤ v`;
* `isOptimal_of_hamiltonian_max`: an admissible pair that maximizes the Hamiltonian along its
  trajectory is optimal, and `V₁¹ = v` there;
* `isOptimal_of_feedback`: the feedback given by a measurable selection of the argmax of the
  Hamiltonian is optimal when its closed-loop trajectory is admissible;
* `hamiltonian_max_of_isOptimal`: conversely, if the value function is a classical solution, an
  optimal pair with the transversality property maximizes the Hamiltonian.

Two points where the statements specify what the source leaves open. The source applies the chain
rule to `v` along the trajectories, which needs them to stay in the domain `Int H¹₊ × (0, ∞)` of
`v`, while admissibility only asks them to stay in `H¹₊ × ℝ₊` for almost every time; the statements
assume that every admissible trajectory (respectively the trajectory considered) stays in the
interior. The well-posedness of the state equation (the semigroup, the Lipschitz nonlinearity and
the unique mild solution) is taken as the data `T` rather than asserted; see
`Domains.Biology.Epidemiology.AgeStructuredEconEpi`.

## References

* G. Fabbri, F. Gozzi and G. Zanco, *Verification results for age-structured models of
  economic–epidemics dynamics*, Journal of Mathematical Economics 93 (2021) 102455,
  doi:10.1016/j.jmateco.2020.102455 (arXiv:2008.07335v1): Section 4, Definition 4.1; Section 5,
  Theorem 5.2 and Corollaries 5.3 and 5.4.
-/

@[expose] public section

namespace WantedExt.Biology.Epidemiology.AgeStructuredEconEpiWanted

open Domains.Biology.Epidemiology.AgeStructuredEconEpi MeasureTheory Set Filter Topology
open scoped ENNReal

/-- **Verification inequality** (Fabbri, Gozzi and Zanco, Theorem 5.2). Let `v` be a classical
solution of the HJB equation on `Int H¹₊ × (0, ∞)` (with `q = A* ∇v`), such that
`e^{-ρ t} v(x(t)) → 0` along every admissible trajectory and every admissible trajectory stays in
`Int H¹₊ × (0, ∞)`. Then the value function of the enlarged problem satisfies `V₁¹ ≤ v` on
`Int H¹₊ × (0, ∞)`.

Source: G. Fabbri, F. Gozzi and G. Zanco, "Verification results for age-structured models of
economic–epidemics dynamics", arXiv:2008.07335v1, Section 5, Theorem 5.2; published in Journal of
Mathematical Economics 93 (2021) 102455 (doi:10.1016/j.jmateco.2020.102455). -/
theorem_wanted value_le_of_isClassicalSolution (P : Params) (T : P.Setting) {v : P.X → ℝ}
    {q : P.X → P.X} (hv : P.IsClassicalSolution T.S T.N v q)
    (hint : ∀ x₀ ∈ P.interior, ∀ zs x, P.IsAdmissible T.S T.N x₀ zs x → ∀ t ≥ 0,
      x t ∈ P.interior)
    (hlim : ∀ x₀ ∈ P.interior, ∀ zs x, P.IsAdmissible T.S T.N x₀ zs x →
      Tendsto (fun t => Real.exp (-P.ρ * t) * v (x t)) atTop (𝓝 0)) :
    ∀ x₀ ∈ P.interior, P.value T.S T.N x₀ ≤ ENNReal.ofReal (v x₀)

/-- **Optimality of a Hamiltonian-maximizing control** (Fabbri, Gozzi and Zanco, Theorem 5.2). Under
the hypotheses of `value_le_of_isClassicalSolution`, an admissible pair `(z, x)` from
`x₀ ∈ Int H¹₊ × (0, ∞)` such that for almost every time `z(t)` maximizes
`ℍ_CV(x(t), ∇v(x(t)); ·)` over `Z` is optimal, and `V₁¹(x₀) = J₁(x₀; z) = v(x₀)`.

Source: G. Fabbri, F. Gozzi and G. Zanco, "Verification results for age-structured models of
economic–epidemics dynamics", arXiv:2008.07335v1, Section 5, Theorem 5.2; published in Journal of
Mathematical Economics 93 (2021) 102455 (doi:10.1016/j.jmateco.2020.102455). -/
theorem_wanted isOptimal_of_hamiltonian_max (P : Params) (T : P.Setting) {v : P.X → ℝ}
    {q : P.X → P.X} (hv : P.IsClassicalSolution T.S T.N v q)
    (hint : ∀ x₀ ∈ P.interior, ∀ zs x, P.IsAdmissible T.S T.N x₀ zs x → ∀ t ≥ 0,
      x t ∈ P.interior)
    (hlim : ∀ x₀ ∈ P.interior, ∀ zs x, P.IsAdmissible T.S T.N x₀ zs x →
      Tendsto (fun t => Real.exp (-P.ρ * t) * v (x t)) atTop (𝓝 0))
    {x₀ : P.X} (hx₀ : x₀ ∈ P.interior) {zs : ℝ → P.ZSp} {x : ℝ → P.X}
    (hadm : P.IsAdmissible T.S T.N x₀ zs x)
    (hmax : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      IsGreatest ((fun z => P.hamiltonian T.N (x t) (P.grad v (x t)) (q (x t)) z) '' P.ZSet)
        (P.hamiltonian T.N (x t) (P.grad v (x t)) (q (x t)) (zs t))) :
    P.J zs x = ENNReal.ofReal (v x₀) ∧ P.value T.S T.N x₀ = ENNReal.ofReal (v x₀)

/-- **Optimal feedback** (Fabbri, Gozzi and Zanco, Corollary 5.3). Under the hypotheses of
`value_le_of_isClassicalSolution`, let `G` be a measurable selection of the argmax of
`ℍ_CV(x, ∇v(x); ·)` over `Z` on `Int H¹₊ × (0, ∞)`. If `(z, x)` is an admissible pair from
`x₀ ∈ Int H¹₊ × (0, ∞)` whose control is the feedback, `z(t) = G(x(t))` for almost every `t` (the
closed-loop equation holds along `x`), then it is optimal, and `V₁¹(x₀) = J₁(x₀; z) = v(x₀)`.

Source: G. Fabbri, F. Gozzi and G. Zanco, "Verification results for age-structured models of
economic–epidemics dynamics", arXiv:2008.07335v1, Section 5, Corollary 5.3; published in Journal
of Mathematical Economics 93 (2021) 102455 (doi:10.1016/j.jmateco.2020.102455). -/
theorem_wanted isOptimal_of_feedback (P : Params) [MeasurableSpace P.X] [BorelSpace P.X]
    [MeasurableSpace P.ZSp] [BorelSpace P.ZSp] (T : P.Setting) {v : P.X → ℝ}
    {q : P.X → P.X} (hv : P.IsClassicalSolution T.S T.N v q)
    (hint : ∀ x₀ ∈ P.interior, ∀ zs x, P.IsAdmissible T.S T.N x₀ zs x → ∀ t ≥ 0,
      x t ∈ P.interior)
    (hlim : ∀ x₀ ∈ P.interior, ∀ zs x, P.IsAdmissible T.S T.N x₀ zs x →
      Tendsto (fun t => Real.exp (-P.ρ * t) * v (x t)) atTop (𝓝 0))
    {G : P.X → P.ZSp} (hG : Measurable G) (hGZ : ∀ x ∈ P.interior, G x ∈ P.ZSet)
    (hGmax : ∀ x ∈ P.interior,
      IsGreatest ((fun z => P.hamiltonian T.N x (P.grad v x) (q x) z) '' P.ZSet)
        (P.hamiltonian T.N x (P.grad v x) (q x) (G x)))
    {x₀ : P.X} (hx₀ : x₀ ∈ P.interior) {zs : ℝ → P.ZSp} {x : ℝ → P.X}
    (hadm : P.IsAdmissible T.S T.N x₀ zs x)
    (hloop : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), zs t = G (x t)) :
    P.J zs x = ENNReal.ofReal (v x₀) ∧ P.value T.S T.N x₀ = ENNReal.ofReal (v x₀)

/-- **Necessary condition for optimality** (Fabbri, Gozzi and Zanco, Corollary 5.4). Suppose that
the value function `V₁¹ = v` of the enlarged problem is a classical solution of the HJB equation on
`Int H¹₊ × (0, ∞)`, that `(z, x)` is an optimal admissible pair from `x₀ ∈ Int H¹₊ × (0, ∞)`,
that `x` stays in `Int H¹₊ × (0, ∞)` and `e^{-ρ t} v(x(t)) → 0`. Then for almost every time `z(t)`
maximizes `ℍ_CV(x(t), ∇v(x(t)); ·)` over `Z`.

Source: G. Fabbri, F. Gozzi and G. Zanco, "Verification results for age-structured models of
economic–epidemics dynamics", arXiv:2008.07335v1, Section 5, Corollary 5.4; published in Journal
of Mathematical Economics 93 (2021) 102455 (doi:10.1016/j.jmateco.2020.102455). -/
theorem_wanted hamiltonian_max_of_isOptimal (P : Params) (T : P.Setting) {v : P.X → ℝ}
    {q : P.X → P.X} (hv : P.IsClassicalSolution T.S T.N v q)
    (hV : ∀ x ∈ P.interior, P.value T.S T.N x = ENNReal.ofReal (v x))
    {x₀ : P.X} (hx₀ : x₀ ∈ P.interior) {zs : ℝ → P.ZSp} {x : ℝ → P.X}
    (hadm : P.IsAdmissible T.S T.N x₀ zs x) (hopt : P.J zs x = P.value T.S T.N x₀)
    (hint : ∀ t ≥ 0, x t ∈ P.interior)
    (hlim : Tendsto (fun t => Real.exp (-P.ρ * t) * v (x t)) atTop (𝓝 0)) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      IsGreatest ((fun z => P.hamiltonian T.N (x t) (P.grad v (x t)) (q (x t)) z) '' P.ZSet)
        (P.hamiltonian T.N (x t) (P.grad v (x t)) (q (x t)) (zs t))

end WantedExt.Biology.Epidemiology.AgeStructuredEconEpiWanted

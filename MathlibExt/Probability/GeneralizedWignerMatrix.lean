/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic

/-!
# Generalized Wigner matrices and stochastic domination

A generalized Wigner matrix is a real symmetric or complex Hermitian random matrix whose
upper-triangular entries are independent and centered, with a doubly stochastic variance profile
`sᵢⱼ ≍ N⁻¹` and moments of the rescaled entries `√N hᵢⱼ` bounded uniformly in `N`. The
constants are independent of `N`, so the notion concerns a family of matrices, one for each size
`N` (`IsGeneralizedWigner`); the subexponential class adds a uniform tail bound
(`HasUniformSubexponentialDecay`). Stochastic domination `X ≺ Y` of `N`-dependent families of
random variables (`IsStochasticallyDominatedUniformly`) and events holding with overwhelming
probability (`HoldsWithOverwhelmingProbability`) are the notions of high-probability bounds used
with them.

The two symmetry classes `β = 1` (real symmetric) and `β = 2` (complex Hermitian) are the scalar
fields `𝕜 = ℝ` and `𝕜 = ℂ` of an `RCLike` field. The matrix of size `N` lives on its own
probability space `Ω N`.

## References

* L. Erdős, H.-T. Yau and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*,
  Adv. Math. 229 (2012), 1435–1515, Section 2.1, equations (2.1)–(2.6).
* L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a general class of
  random matrices*, Electron. J. Probab. 18 (2013), no. 59, Section 2, equations (2.1)–(2.6) and
  Definition 2.1.
-/

namespace MetaMathlibExt.GeneralizedWigner

open MeasureTheory ProbabilityTheory

@[expose] public noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜] {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]

/-- **Variance profile.** For a family of random `N × N` matrices `H N` on probability spaces
`(Ω N, P N)`, the variance `sᵢⱼ = E[|hᵢⱼ|²]` of the entry `(i, j)` of `H N`.

Source: L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a general class
of random matrices*, Electron. J. Probab. 18 (2013), no. 59, Section 2, equation (2.1). -/
public def entryVariance (P : ∀ N, Measure (Ω N)) (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) 𝕜)
    (N : ℕ) (i j : Fin N) : ℝ :=
  ∫ ω, ‖H N ω i j‖ ^ 2 ∂P N

/-- **Generalized Wigner matrices.** A family `H = (H N)_{N}` of random matrices, `H N` an
`N × N` matrix over `𝕜 = ℝ` (real symmetric, `β = 1`) or `𝕜 = ℂ` (complex Hermitian, `β = 2`) on
the probability space `(Ω N, P N)`, is a family of generalized Wigner matrices when, for every
`N`:

* every `H N ω` is Hermitian (real symmetric when `𝕜 = ℝ`), and its entries are random variables;
* the upper-triangular entries `{hᵢⱼ : i ≤ j}` are independent and centered, `E[hᵢⱼ] = 0`;
* the variances `sᵢⱼ = E[|hᵢⱼ|²]` (`entryVariance`) form a doubly stochastic profile:
  `∑ⱼ sᵢⱼ = 1` for every `i`, and `c₁ N⁻¹ ≤ sᵢⱼ ≤ C₁ N⁻¹` for all `i, j`, with constants
  `0 < c₁ ≤ C₁` independent of `N`;
* for every integer `p ≥ 1` there is a constant `C_p`, independent of `N`, with
  `E[|√N hᵢⱼ|^p] ≤ C_p` for all `i, j`.

Erdős, Knowles, Yau and Yin state the moment condition for `ζᵢⱼ = sᵢⱼ^{-1/2} hᵢⱼ`; since
`√N hᵢⱼ = (N sᵢⱼ)^{1/2} ζᵢⱼ` with `c₁ ≤ N sᵢⱼ ≤ C₁`, the form used here is equivalent to theirs.
Further conditions on the real and imaginary
parts that some universality results impose in the complex case are not part of this definition.

Source: L. Erdős, H.-T. Yau and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*,
Adv. Math. 229 (2012), 1435–1515, Section 2.1, equations (2.1), (2.2), (2.5) and (2.6); L. Erdős,
A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a general class of random
matrices*, Electron. J. Probab. 18 (2013), no. 59, Section 2, equations (2.1), (2.3), (2.5) and
(2.6). -/
public structure IsGeneralizedWigner (P : ∀ N, Measure (Ω N))
    (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) 𝕜) : Prop where
  /-- Each `P N` is a probability measure. -/
  isProbabilityMeasure : ∀ N, IsProbabilityMeasure (P N)
  /-- Each sample is a Hermitian matrix. -/
  isHermitian : ∀ N ω, (H N ω).IsHermitian
  /-- Each entry is a random variable. -/
  measurable_entry : ∀ N (i j : Fin N), Measurable fun ω => H N ω i j
  /-- The upper-triangular entries are independent. -/
  iIndepFun_upper : ∀ N, iIndepFun
    (fun (e : {e : Fin N × Fin N // e.1 ≤ e.2}) (ω : Ω N) => H N ω e.1.1 e.1.2) (P N)
  /-- The entries are centered. -/
  integral_entry : ∀ N (i j : Fin N), ∫ ω, H N ω i j ∂P N = 0
  /-- The rows of the variance profile sum to one. -/
  sum_entryVariance : ∀ N (i : Fin N), ∑ j, entryVariance P H N i j = 1
  /-- The variances are of order `N⁻¹`, with constants independent of `N`. -/
  entryVariance_bounds : ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ c₁ ≤ C₁ ∧ ∀ N (i j : Fin N),
    c₁ / N ≤ entryVariance P H N i j ∧ entryVariance P H N i j ≤ C₁ / N
  /-- The moments of the rescaled entries `√N hᵢⱼ` are bounded independently of `N`. -/
  moment_bounds : ∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, ∀ N (i j : Fin N),
    ∫⁻ ω, ENNReal.ofReal ((Real.sqrt N * ‖H N ω i j‖) ^ p) ∂P N ≤ ENNReal.ofReal C

/-- **Uniform subexponential decay.** The rescaled entries `√N hᵢⱼ` of a family of random
matrices have uniformly subexponential tails: there are constants `C, c, α > 0`, independent of
`N`, with `P(|√N hᵢⱼ| > t) ≤ C e^{-c t^α}` for all `N`, all `i, j` and all `t > 0`. Generalized
Wigner matrices with this property form the subexponential class.

Source: L. Erdős, H.-T. Yau and J. Yin, *Rigidity of eigenvalues of generalized Wigner matrices*,
Adv. Math. 229 (2012), 1435–1515, Section 2, equation (2.17) (stated there with the normalization
by `sᵢⱼ^{1/2}`). -/
public def HasUniformSubexponentialDecay (P : ∀ N, Measure (Ω N))
    (H : ∀ N, Ω N → Matrix (Fin N) (Fin N) 𝕜) : Prop :=
  ∃ C c α : ℝ, 0 < C ∧ 0 < c ∧ 0 < α ∧ ∀ N (i j : Fin N) (t : ℝ), 0 < t →
    P N {ω | t < Real.sqrt N * ‖H N ω i j‖} ≤ ENNReal.ofReal (C * Real.exp (-(c * t ^ α)))

/-- **Stochastic domination.** Let `X = (X^{(N)}(u))` be a family of complex random variables and
`Y = (Y^{(N)}(u))` a family of nonnegative random variables, indexed by `N` and by `u` in a
possibly `N`-dependent parameter set `U^{(N)}`, with `X^{(N)}(u)` and `Y^{(N)}(u)` defined on the
probability space `(Ω N, P N)`. Then `X` is stochastically dominated by `Y`, uniformly in `u`,
written `X ≺ Y`, when for every `ε > 0` and every `D > 0` there is `N₀(ε, D)` such that for all
`N ≥ N₀(ε, D)`,

  `sup_{u ∈ U^{(N)}} P(|X^{(N)}(u)| > N^ε Y^{(N)}(u)) ≤ N^{-D}`.

A family of nonnegative random variables is the case of real values.

Source: L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a general class
of random matrices*, Electron. J. Probab. 18 (2013), no. 59, Section 2, Definition 2.1. -/
public def IsStochasticallyDominatedUniformly {U : ℕ → Type*} (P : ∀ N, Measure (Ω N))
    (X : ∀ N, U N → Ω N → ℂ) (Y : ∀ N, U N → Ω N → NNReal) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N → ∀ u : U N,
    P N {ω | (N : ℝ) ^ ε * (Y N u ω : ℝ) < ‖X N u ω‖} ≤ ENNReal.ofReal ((N : ℝ) ^ (-D))

/-- **Overwhelming probability.** A family of events `Ξ^{(N)} ⊆ Ω N` holds with overwhelming
probability (or very high probability) when for every `D > 0` there is `N₀(D)` such that
`P(Ξ^{(N)}) ≥ 1 - N^{-D}` for all `N ≥ N₀(D)`.

Source: L. Erdős, A. Knowles, H.-T. Yau and J. Yin, *The local semicircle law for a general class
of random matrices*, Electron. J. Probab. 18 (2013), no. 59, Section 2, after Definition 2.1
(stated there as `P((Ξ^{(N)})ᶜ) ≤ N^{-D}`). -/
public def HoldsWithOverwhelmingProbability (P : ∀ N, Measure (Ω N)) (Ξ : ∀ N, Set (Ω N)) :
    Prop :=
  ∀ D : ℝ, 0 < D → ∃ N₀ : ℕ, ∀ N, N₀ ≤ N →
    ENNReal.ofReal (1 - (N : ℝ) ^ (-D)) ≤ P N (Ξ N)

end

end MetaMathlibExt.GeneralizedWigner

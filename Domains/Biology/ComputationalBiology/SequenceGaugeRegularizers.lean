/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Regression.PenalizedLeastSquares
public import CSLibExt.MachineLearning.GaussianProcessRegression
import Mathlib.Tactic

/-!
# Gauge regularizers that induce Gaussian-process priors

A real-valued function on the sequences `x : Fin ℓ → A` of length `ℓ` over a finite alphabet
`A` (a sequence-function map, such as a fitness landscape) can be written as a sum of weights on
subsequences. A subsequence feature `(S, s)` is a set `S` of positions with a character `s i` at
each position `i ∈ S`; there are `(|A| + 1) ^ ℓ` of them (`card_subsequenceFeature`). The design
matrix `Φ` has entry `1` at `(x, (S, s))` when `x` restricted to `S` is `s`, and `0` otherwise, so
that a weight vector `w` represents the landscape `Φ w` (`designMatrix`). Every landscape has
such a representation (`designMatrix_surjective`), but not a unique one: the gauge freedoms are
the null space `G` of `Φ` (`gaugeFreedoms`). A linear gauge is a complement `Θ` of `G`
(`IsLinearGauge`), in which every landscape has exactly one representative
(`existsUnique_mem_designMatrix_mulVec`).

For training sequences `X` with measurements `y`, a positive definite `Λ` and `β > 0`, the
penalized estimate `w_OPT(Λ, β)` minimizes `‖y - Φ_X w‖² + β wᵀ Λ w`, where `Φ_X` is the matrix of
the rows of `Φ` at `X` (`Cslib.MachineLearning.LeastSquares.penalizedEstimate`). `Λ` is a
`Θ`-regularizer when `w_OPT(Λ, β)` lies in `Θ` for all `β > 0`, `X` and `y`
(`IsGaugeRegularizer`), and it induces the Gaussian-process prior `N(0, K)` when `Φ w_OPT(Λ, σ²)`
is the posterior mean `K_{*X} (K_{XX} + σ² I)⁻¹ y` of Gaussian-process regression with noise
variance `σ²`, for every `σ² > 0` (`posteriorMean`, `InducesPrior`).

## Main definitions

* `SubsequenceFeature A ℓ`, `designMatrix A ℓ`, `gaugeFreedoms A ℓ`, `IsLinearGauge`.
* `IsGaugeRegularizer A ℓ Θ Λ`: `Λ` is a `Θ`-regularizer.
* `posteriorMean A ℓ K σ2 X y`: the posterior mean of Gaussian-process regression.
* `InducesPrior A ℓ Λ K`: `Λ` induces the prior `N(0, K)`.

## Main results

* `card_subsequenceFeature`, `designMatrix_surjective`, `existsUnique_mem_designMatrix_mulVec`.
* `isGaugeRegularizer_of_orthogonalizes`: a matrix that orthogonalizes `Θ` and the gauge
  freedoms is a `Θ`-regularizer.
* `isGaugeRegularizer_and_inducesPrior`: for every linear gauge `Θ`, every positive definite `K`
  and every matrix `B` with null space `Θ`, `Φᵀ K⁻¹ Φ + Bᵀ B` is a `Θ`-regularizer that induces
  `N(0, K)`.
* `exists_isGaugeRegularizer_and_inducesPrior`: such a regularizer exists for every linear gauge
  and every positive definite kernel.
* `condDistrib_eq_multivariateGaussian_designMatrix_mulVec`: for jointly Gaussian landscape
  values and noisy measurements, the conditional law of the landscape given the measurements is
  Gaussian with mean `Φ w_OPT(Λ, σ²)`, for the regularizer `Λ` above.

## Implementation notes

The training sequences are a family `X : Fin t → (Fin ℓ → A)`, so a sequence may be measured more
than once; Petti, Martí-Gómez, Kinney, Zhou and McCandlish take a set of training sequences. The
penalized estimate is the closed form `(Φ_Xᵀ Φ_X + β Λ)⁻¹ Φ_Xᵀ y`, and
`Cslib.MachineLearning.LeastSquares.penalizedObjective_penalizedEstimate_lt` shows that it is the
unique minimizer for a positive definite `Λ` and `β > 0`. The maximum a posteriori estimate of
their Definition 4 is the mean of the posterior law (3), as they state; `posteriorMean` is that
mean, written with `Cslib.MachineLearning.GaussianProcessRegression.kernelMatrix`, and
`condDistrib_eq_multivariateGaussian_designMatrix_mulVec` identifies it, through
`Cslib.MachineLearning.GaussianProcessRegression.condDistrib_test_given_targets`, with the mean of
the conditional law of the landscape.

## References

* S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions over
  biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
  J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692): Sect. 2.1 (the
  design matrix), Definitions 1–5 (Sects. 2.2 and 2.3), Lemma 1 and the orthogonalization
  criterion Lemma 2 (Sect. 3.1), and Theorem 1 (Sect. 3) with its proof (Sect. 3.3).
-/

@[expose] public section

set_option autoImplicit false

open Matrix Cslib.MachineLearning.LeastSquares Cslib.MachineLearning.GaussianProcessRegression

namespace Domains.Biology.ComputationalBiology.SequenceGaugeRegularizers

variable (A : Type*) [Fintype A] [DecidableEq A] (ℓ : ℕ)

/-- **Subsequence features.** For a finite alphabet `A` and a length `ℓ`, the pairs $(S, s)$ of a
set `S` of positions in `Fin ℓ` and a character $s_i \in A$ at each position $i \in S$, the empty
set of positions included.

Source: introduced here, for the set of subsequences of S. Petti, C. Martí-Gómez, J. B. Kinney, J.
Zhou and D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian
process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at
PubMed Central, PMC13128692), Sect. 2.1. -/
abbrev SubsequenceFeature : Type _ :=
  Σ S : Finset (Fin ℓ), (S → A)

/-- **Design matrix of sequence space.** For a finite alphabet `A` and a length `ℓ`, the real matrix
with a row for each sequence `x : Fin ℓ → A` and a column for each subsequence feature $(S, s)$,
whose entry is $1$ if $x_i = s_i$ for every position $i \in S$ and $0$ otherwise.

Source: introduced here, for the matrix `Φ` of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and
D. M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process
priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed
Central, PMC13128692), Sect. 2.1. -/
def designMatrix : Matrix (Fin ℓ → A) (SubsequenceFeature A ℓ) ℝ :=
  fun x f => if (fun i : f.1 => x i) = f.2 then 1 else 0

/-- **Gauge freedoms.** For a finite alphabet `A` and a length `ℓ`, the null space of the design
matrix: the weight vectors `w` on subsequence features with $\Phi w = 0$.

Source: introduced here, for Definition 1 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D.
M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process
priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed
Central, PMC13128692), Sect. 2.2. -/
def gaugeFreedoms : Submodule ℝ (SubsequenceFeature A ℓ → ℝ) :=
  LinearMap.ker (toLin' (designMatrix A ℓ))

/-- **Linear gauges.** For a finite alphabet `A` and a length `ℓ`, a real subspace `Θ` of the weight
vectors on subsequence features is a linear gauge if it is a complement of the gauge freedoms.

Source: introduced here, for Definition 2 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D.
M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process
priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed
Central, PMC13128692), Sect. 2.2. -/
def IsLinearGauge (Θ : Submodule ℝ (SubsequenceFeature A ℓ → ℝ)) : Prop :=
  IsCompl Θ (gaugeFreedoms A ℓ)

/-- **Gauge regularizers.** For a finite alphabet `A`, a length `ℓ`, a real subspace `Θ` of the
weight vectors on subsequence features and a matrix `Λ` on subsequence features, `Λ` is positive
definite and, for every number `t` of measurements, all training sequences
`X : Fin t → (Fin ℓ → A)`, measurements `y : Fin t → ℝ` and $\beta > 0$, the penalized estimate
$(\Phi_X^{\mathsf T} \Phi_X + \beta \Lambda)^{-1} \Phi_X^{\mathsf T} y$ lies in `Θ`, where $\Phi_X$
is the matrix of the rows of the design matrix at `X`.

Source: introduced here, for the `Θ`-regularizers of Definition 3 of S. Petti, C. Martí-Gómez, J. B.
Kinney, J. Zhou and D. M. McCandlish, "On learning functions over biological sequence space:
relating Gaussian process priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026),
article 78 (read at PubMed Central, PMC13128692), Sect. 2.2, which is stated there for a set of
training sequences and with the estimate defined as the minimizer of the objective. -/
def IsGaugeRegularizer (Θ : Submodule ℝ (SubsequenceFeature A ℓ → ℝ))
    (Λ : Matrix (SubsequenceFeature A ℓ) (SubsequenceFeature A ℓ) ℝ) : Prop :=
  Λ.PosDef ∧ ∀ (t : ℕ) (X : Fin t → (Fin ℓ → A)) (y : Fin t → ℝ) (β : ℝ), 0 < β →
    penalizedEstimate ((designMatrix A ℓ).submatrix X id) y Λ β ∈ Θ

/-- **Posterior mean of Gaussian-process regression on sequences.** For a finite alphabet `A`, a
length `ℓ`, a kernel `K` on the sequences `Fin ℓ → A`, a noise variance $\sigma^2$, training
sequences `X : Fin t → (Fin ℓ → A)` and measurements `y : Fin t → ℝ`, the function on sequences
$K_{*X} (K_{XX} + \sigma^2 I)^{-1} y$, where $K_{*X}$ is the matrix of the columns of `K` at `X` and
$K_{XX}$ that of its rows and columns at `X`.

Source: introduced here, for the maximum a posteriori estimate $f_{\mathrm{MAP}}(K, \sigma_n^2)$ of
Definition 4 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning
functions over biological sequence space: relating Gaussian process priors, regularization, and
gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect.
2.3, which is given there as the mean of the posterior law (3), for a positive definite `K`. -/
noncomputable def posteriorMean (K : Matrix (Fin ℓ → A) (Fin ℓ → A) ℝ) (σ2 : ℝ) {t : ℕ}
    (X : Fin t → (Fin ℓ → A)) (y : Fin t → ℝ) : (Fin ℓ → A) → ℝ :=
  (kernelMatrix (fun a b => K a b) id X * (kernelMatrix (fun a b => K a b) X X + σ2 • 1)⁻¹) *ᵥ y

/-- **Regularizers inducing a Gaussian-process prior.** For a finite alphabet `A`, a length `ℓ`, a
matrix `Λ` on subsequence features and a kernel `K` on sequences, for every number `t` of
measurements, all training sequences `X : Fin t → (Fin ℓ → A)`, measurements `y : Fin t → ℝ` and
$\sigma^2 > 0$, the landscape $\Phi w$ of the penalized estimate
$w = (\Phi_X^{\mathsf T} \Phi_X + \sigma^2 \Lambda)^{-1} \Phi_X^{\mathsf T} y$ is the posterior mean
$K_{*X} (K_{XX} + \sigma^2 I)^{-1} y$.

Source: introduced here, for Definition 5 of S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D.
M. McCandlish, "On learning functions over biological sequence space: relating Gaussian process
priors, regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed
Central, PMC13128692), Sect. 2.3, which is stated there for a set of training sequences, with the
maximum a posteriori estimate. -/
def InducesPrior (Λ : Matrix (SubsequenceFeature A ℓ) (SubsequenceFeature A ℓ) ℝ)
    (K : Matrix (Fin ℓ → A) (Fin ℓ → A) ℝ) : Prop :=
  ∀ (t : ℕ) (X : Fin t → (Fin ℓ → A)) (y : Fin t → ℝ) (σ2 : ℝ), 0 < σ2 →
    designMatrix A ℓ *ᵥ penalizedEstimate ((designMatrix A ℓ).submatrix X id) y Λ σ2 =
      posteriorMean A ℓ K σ2 X y

omit [DecidableEq A] in
/-- **Number of subsequence features.** For a finite alphabet `A` with $\alpha$ characters and a
length `ℓ`, there are $(\alpha + 1)^{\ell}$ subsequence features.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.1. -/
theorem card_subsequenceFeature :
    Fintype.card (SubsequenceFeature A ℓ) = (Fintype.card A + 1) ^ ℓ := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_coe]
  have h := Finset.sum_pow_mul_eq_add_pow (Fintype.card A) 1 (Finset.univ : Finset (Fin ℓ))
  simp only [one_pow, mul_one, Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- **Every landscape has a weight representation.** For a finite alphabet `A` and a length `ℓ`,
every real function `f` on the sequences `Fin ℓ → A` is $\Phi w$ for some weight vector `w` on
subsequence features, where `Φ` is the design matrix.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Sect. 2.1, which writes
every function on sequence space as a weighted sum of the indicators of subsequence features. -/
theorem designMatrix_surjective : Function.Surjective (toLin' (designMatrix A ℓ)) := by
  classical
  intro g
  let full : (Fin ℓ → A) → SubsequenceFeature A ℓ := fun x => ⟨Finset.univ, fun i => x i⟩
  have hfull : ∀ x x', designMatrix A ℓ x (full x') = if x = x' then 1 else 0 := by
    intro x x'
    simp only [designMatrix, full]
    by_cases hx : x = x'
    · subst hx; simp
    · have hne : ¬((fun i : (Finset.univ : Finset (Fin ℓ)) => x i) =
          fun i : (Finset.univ : Finset (Fin ℓ)) => x' i) := fun h =>
        hx (funext fun i => congrFun h (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset (Fin ℓ))))
      simp only [hx, hne, ↓reduceIte]
  refine ⟨fun f => ∑ x', if full x' = f then g x' else 0, ?_⟩
  ext x
  rw [toLin'_apply]
  simp only [mulVec, dotProduct, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, hfull, ite_mul, one_mul, zero_mul, ↓reduceIte]

/-- **Representatives in a linear gauge.** For a finite alphabet `A`, a length `ℓ` and a linear
gauge `Θ`, every real function `f` on the sequences `Fin ℓ → A` is $\Phi \theta$ for exactly one
weight vector $\theta \in \Theta$, where `Φ` is the design matrix.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), the note after
Definition 2 (Sect. 2.2). -/
theorem existsUnique_mem_designMatrix_mulVec {Θ : Submodule ℝ (SubsequenceFeature A ℓ → ℝ)}
    (hΘ : IsLinearGauge A ℓ Θ) (f : (Fin ℓ → A) → ℝ) :
    ∃! θ, θ ∈ Θ ∧ designMatrix A ℓ *ᵥ θ = f := by
  classical
  obtain ⟨w, hw⟩ := designMatrix_surjective A ℓ f
  rw [toLin'_apply] at hw
  obtain ⟨θ, hθ, g, hg, hθg⟩ := Submodule.mem_sup.1 (hΘ.sup_eq_top ▸ Submodule.mem_top (x := w))
  have hΦg : designMatrix A ℓ *ᵥ g = 0 := by
    rwa [gaugeFreedoms, LinearMap.mem_ker, toLin'_apply] at hg
  refine ⟨θ, ⟨hθ, by rw [← hw, ← hθg, mulVec_add, hΦg, add_zero]⟩, ?_⟩
  rintro θ' ⟨hθ', hΦθ'⟩
  have hsub : θ' - θ ∈ gaugeFreedoms A ℓ := by
    rw [gaugeFreedoms, LinearMap.mem_ker, toLin'_apply, mulVec_sub, hΦθ', ← hw, ← hθg, mulVec_add,
      hΦg, add_zero, sub_self]
  have hzero := (Submodule.disjoint_def.1 hΘ.disjoint) _ (Θ.sub_mem hθ' hθ) hsub
  exact sub_eq_zero.1 hzero

/-- **Orthogonalizing matrices are gauge regularizers.** For a finite alphabet `A`, a length `ℓ`, a
linear gauge `Θ` and a matrix `Λ` on subsequence features that orthogonalizes `Θ` and the gauge
freedoms, `Λ` is a `Θ`-regularizer.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Lemma 1 (Sect. 3.1). -/
theorem isGaugeRegularizer_of_orthogonalizes {Θ : Submodule ℝ (SubsequenceFeature A ℓ → ℝ)}
    (hΘ : IsLinearGauge A ℓ Θ)
    {Λ : Matrix (SubsequenceFeature A ℓ) (SubsequenceFeature A ℓ) ℝ}
    (hΛ : Orthogonalizes Λ Θ (gaugeFreedoms A ℓ)) : IsGaugeRegularizer A ℓ Θ Λ :=
  ⟨hΛ.1, fun _ X y _ hβ => penalizedEstimate_mem_of_orthogonalizes hΘ hΛ X y hβ⟩

/-- **Gauge regularizers that induce a Gaussian-process prior.** For a finite alphabet `A`, a length
`ℓ`, a linear gauge `Θ`, a positive definite kernel `K` on the sequences `Fin ℓ → A` and a real
matrix `B` with a column for each subsequence feature and null space `Θ`, the matrix
$\Lambda = \Phi^{\mathsf T} K^{-1} \Phi + B^{\mathsf T} B$, where `Φ` is the design matrix, is a
`Θ`-regularizer that induces the Gaussian-process prior $\mathcal N(0, K)$: for all training
sequences `X`, measurements `y` and $\sigma^2 > 0$, the landscape $\Phi w$ of the penalized estimate
`w` with penalty `Λ` and weight $\sigma^2$ is the posterior mean
$K_{*X} (K_{XX} + \sigma^2 I)^{-1} y$.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Theorem 1 (Sect. 3) and
its proof (Sect. 3.3). -/
theorem isGaugeRegularizer_and_inducesPrior {Θ : Submodule ℝ (SubsequenceFeature A ℓ → ℝ)}
    (hΘ : IsLinearGauge A ℓ Θ) {K : Matrix (Fin ℓ → A) (Fin ℓ → A) ℝ} (hK : K.PosDef)
    {m : Type*} [Fintype m] (B : Matrix m (SubsequenceFeature A ℓ) ℝ)
    (hB : LinearMap.ker (toLin' B) = Θ) :
    IsGaugeRegularizer A ℓ Θ ((designMatrix A ℓ)ᵀ * K⁻¹ * designMatrix A ℓ + Bᵀ * B) ∧
      InducesPrior A ℓ ((designMatrix A ℓ)ᵀ * K⁻¹ * designMatrix A ℓ + Bᵀ * B) K := by
  refine ⟨isGaugeRegularizer_of_orthogonalizes A ℓ hΘ
    (orthogonalizes_transpose_mul_mul_add hΘ hK.inv B hB), fun t X y σ2 hσ => ?_⟩
  rw [mulVec_penalizedEstimate_of_eq_add (designMatrix_surjective A ℓ) hΘ hK.inv B hB X y hσ,
    penalizedEstimate_submatrix_one_inv hK X y hσ]
  rfl

/-- **Existence of gauge regularizers that induce a prior.** For a finite alphabet `A`, a length
`ℓ`, every linear gauge `Θ` and every positive definite kernel `K` on the sequences `Fin ℓ → A`,
some matrix on subsequence features is a `Θ`-regularizer that induces the Gaussian-process prior
$\mathcal N(0, K)$.

Source: S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M. McCandlish, "On learning functions
over biological sequence space: relating Gaussian process priors, regularization, and gauge fixing",
J. Math. Biol. 92 (2026), article 78 (read at PubMed Central, PMC13128692), Theorem 1 (Sect. 3). -/
theorem exists_isGaugeRegularizer_and_inducesPrior
    {Θ : Submodule ℝ (SubsequenceFeature A ℓ → ℝ)} (hΘ : IsLinearGauge A ℓ Θ)
    {K : Matrix (Fin ℓ → A) (Fin ℓ → A) ℝ} (hK : K.PosDef) :
    ∃ Λ, IsGaugeRegularizer A ℓ Θ Λ ∧ InducesPrior A ℓ Λ K := by
  classical
  set B := LinearMap.toMatrix' ((gaugeFreedoms A ℓ).projection Θ hΘ.symm) with hBdef
  have hB : LinearMap.ker (toLin' B) = Θ := by
    rw [hBdef, toLin'_toMatrix', Submodule.ker_projection]
  exact ⟨_, isGaugeRegularizer_and_inducesPrior A ℓ hΘ hK B hB⟩

/-- **The posterior law of the landscape is centred at the regularized fit.** Let `A` be a finite
alphabet, `ℓ` a length, `Θ` a linear gauge, `K` a positive definite kernel on the sequences
`Fin ℓ → A`, `B` a real matrix with a column for each subsequence feature and null space `Θ`,
$\sigma^2 > 0$, and `X : Fin t → (Fin ℓ → A)` training sequences. Let `V` be a measurable random
vector, on a probability space, of the values of a landscape at all sequences and of `t`
measurements, whose law is the Gaussian with mean $0$ and the covariance of Gaussian-process
regression with kernel `K` and noise variance $\sigma^2$ at all sequences and at `X`. Then for
almost every value `y` of the measurements, the conditional law of the landscape given the
measurements `y` is the Gaussian with mean $\Phi w$, where `w` is the penalized estimate for the
rows of the design matrix `Φ` at `X` with penalty $\Phi^{\mathsf T} K^{-1} \Phi + B^{\mathsf T} B$
and weight $\sigma^2$, and with covariance $K - K_{*X} (K_{XX} + \sigma^2 I)^{-1} K_{X*}$.

Source: derived here, from
`Cslib.MachineLearning.GaussianProcessRegression.condDistrib_test_given_targets` and
`isGaugeRegularizer_and_inducesPrior`; S. Petti, C. Martí-Gómez, J. B. Kinney, J. Zhou and D. M.
McCandlish, "On learning functions over biological sequence space: relating Gaussian process priors,
regularization, and gauge fixing", J. Math. Biol. 92 (2026), article 78 (read at PubMed Central,
PMC13128692), state the posterior law (3) in Definition 4 (Sect. 2.3). -/
theorem condDistrib_eq_multivariateGaussian_designMatrix_mulVec {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    {Θ : Submodule ℝ (SubsequenceFeature A ℓ → ℝ)} (hΘ : IsLinearGauge A ℓ Θ)
    {K : Matrix (Fin ℓ → A) (Fin ℓ → A) ℝ} (hK : K.PosDef) {m : Type*} [Fintype m]
    (B : Matrix m (SubsequenceFeature A ℓ) ℝ) (hB : LinearMap.ker (toLin' B) = Θ) {σ2 : ℝ}
    (hσ : 0 < σ2) {t : ℕ} (X : Fin t → (Fin ℓ → A))
    {V : Ω → EuclideanSpace ℝ ((Fin ℓ → A) ⊕ Fin t)} (hV : Measurable V)
    (hlaw : P.map V = ProbabilityTheory.multivariateGaussian 0
      (jointCov (fun a b => K a b) σ2 id X)) :
    ∀ᵐ y ∂P.map (fun ω => toEuclideanLin (targetPart (τ := Fin ℓ → A)) (V ω)),
      ProbabilityTheory.condDistrib (fun ω => toEuclideanLin (testPart (ν := Fin t)) (V ω))
          (fun ω => toEuclideanLin (targetPart (τ := Fin ℓ → A)) (V ω)) P y =
        ProbabilityTheory.multivariateGaussian
          (WithLp.toLp 2 (designMatrix A ℓ *ᵥ penalizedEstimate ((designMatrix A ℓ).submatrix X id)
            (WithLp.ofLp y) ((designMatrix A ℓ)ᵀ * K⁻¹ * designMatrix A ℓ + Bᵀ * B) σ2))
          (K - K.submatrix id X * (K.submatrix X X + σ2 • 1)⁻¹ * K.submatrix X id) := by
  have hk : (kernelMatrix (fun a b => K a b) (Sum.elim id X) (Sum.elim id X)).PosSemidef :=
    hK.posSemidef.submatrix (Sum.elim id X)
  have h := condDistrib_test_given_targets (fun a b => K a b) hσ id X hk hV hlaw
  filter_upwards [h] with y hy
  rw [hy, (isGaugeRegularizer_and_inducesPrior A ℓ hΘ hK B hB).2 t X (WithLp.ofLp y) σ2 hσ]
  rfl

end Domains.Biology.ComputationalBiology.SequenceGaugeRegularizers

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Kernel.Basic
public import MathlibExt.Probability.Distributions.Multinomial

/-!
# Λ-Fleming–Viot processes with finite-alleles mutation, and Bayesian inference of `Λ`

Fix `d` genetic types, a mutation parameter `θ`, a mutation matrix `M` (`M j i` is the
probability that a mutant of type `j` has type `i`) and a finite measure `Λ` on `[0, 1]` (a
measure on `unitInterval`, as in `LambdaCoalescent`). The **Λ-Fleming–Viot process with
recurrent, finite-sites, finite-alleles mutation** (Koskela, Jenkins and Spanò 2018, Section 2)
is the Markov process on the simplex of type frequencies
`S_d = {x ∈ [0, 1]^d : ∑ᵢ xᵢ = 1}` (`freqSimplex d`) with generator (`generator`)

`𝒢 f(x) = Λ{0} / 2 · ∑ᵢⱼ xᵢ (δᵢⱼ - xⱼ) ∂ᵢ∂ⱼ f(x) + θ / 2 · ∑ᵢⱼ xⱼ (Mⱼᵢ - δᵢⱼ) ∂ᵢ f(x)`
`  + ∫_{(0,1]} ∑ᵢ xᵢ (f((1 - r) x + r eᵢ) - f(x)) r⁻² Λ(dr)`.

Units follow the library convention (`Domains/Biology/README.md`): in the time unit of the
generator, a pair of lineages coalesces at rate `Λ [0, 1]` (`1` for the probability measures of
the source), and mutations fall on each lineage at rate `θ / 2`. The source's mutation rate
`θ`, in its equation (1), is this `θ / 2`.

Its genealogy is the Λ-coalescent with mutation: a sample of `n` individuals drawn from the
population at a time has the law of the leaves of the coalescent tree, whose blocks merge at
Pitman's rates `λ_{b,k}` (`LambdaCoalescent.mergerRate`). The source writes the sum over `i`
outside the integral; for a general `Λ` only the sum inside is integrable, and for a `Λ` that
charges no neighbourhood of `0` the two agree.

This file sets up the objects of the source's statements; it constructs no process.

* `generator θ M Λ p x`: `𝒢` applied to a polynomial `p` (polynomials are `C²`).
* `IsTransitionSemigroup θ M Λ κ`: `κ t` is the transition kernel `P_t` of the process at time
  `t ≥ 0`: Markov kernels with `κ 0 x = δₓ` whose moments solve the Kolmogorov forward
  equation `P_t' = P_t 𝒢` on polynomials, `d/dt ∫ p d(κ t x) = ∫ 𝒢 p d(κ t x)` for every
  polynomial `p` (Dynkin's formula). For a finite `Λ`, as `𝒢` maps polynomial functions of
  degree at most `n` on `S_d` to such functions, these equations form, for each `n`, a closed
  linear system, so they determine every moment of `κ t x`, hence `κ t x` (a measure on a
  compact set is determined by its moments).
* `simplexVolume d`: the `(d - 1)`-dimensional Hausdorff measure on `S_d`, against which the
  densities are taken. The source takes its densities "with respect to the `d`-dimensional
  Lebesgue measure `dx`"; as the simplex is null for that measure, this is read as Lebesgue
  measure on the simplex in the `d - 1` coordinates `x₁, …, x_{d-1}`, of which `simplexVolume d`
  is a constant multiple (remark below).
* `sampleCounts ξ n`: the type counts of the first `n` sampled individuals.
* `IsTypeSample μ X ξ P`: `X` has law `μ`, and given `X` the types `ξ j` of the sampled
  individuals are independent with law `X` (a sample from the population at one time).
* `sampleLikelihood`, `samplePosterior`: the likelihood `E[q(n | X)]` of the type counts `n`
  of a sample from a population at stationarity (law `μ`), where `q(n | x)` is the multinomial
  probability (`ProbabilityTheory.multinomialReal`), and the posterior `Q(A | n)` of a prior
  `Q` on measures.

By the moment duality between the Λ-Fleming–Viot process and the Λ-coalescent (Bertoin and
Le Gall 2003; equation (2) of the source), `E[q(n | X)]` is the probability `P^Λ_n(n)` that the
coalescent with mutation, started from `n` lineages, gives the type counts `n`: the source
defines its posterior with `P^Λ_n(n)` and its proofs use `E[q(n | X)]`.

## References

* J. Koskela, P. A. Jenkins and D. Spanò, "Bayesian non-parametric inference for
  Λ-coalescents: Posterior consistency and a parametric method", Bernoulli 24(3) (2018),
  2122–2153, doi:10.3150/16-BEJ923, Sections 2–3 (arXiv:1512.00982).
* J. Bertoin and J.-F. Le Gall, "Stochastic flows associated to coalescent processes",
  Probab. Theory Related Fields 126 (2003), 261–288.
* J. Pitman, *Coalescents with multiple collisions*, Ann. Probab. 27 (1999), 1870–1902.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MvPolynomial unitInterval
open scoped ENNReal

noncomputable section

namespace Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot

variable {d : ℕ}

/-- The **simplex of type frequencies** `S_d = {x ∈ ℝ^d : xᵢ ≥ 0, ∑ᵢ xᵢ = 1}`: the relative
frequencies of `d` genetic types in a population. -/
def freqSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- **Lebesgue measure on the simplex of type frequencies**, taken as the `(d - 1)`-dimensional
Hausdorff measure of `Fin d → ℝ` (with Mathlib's sup metric) on `S_d`.

Remark, not proved here: for `d ≥ 2` it is a translation-invariant, locally finite and nonzero
measure on the hyperplane `∑ᵢ xᵢ = 1`, so, by uniqueness of Haar measure, a constant multiple
of the Lebesgue measure `dx₁ ⋯ dx_{d-1}` of the coordinates `x₁, …, x_{d-1}`; for `d = 1` it is
the point mass of the one-point simplex. Constant multiples change no statement about
densities used here (whether a density exists, or a ratio of densities at a point). -/
def simplexVolume (d : ℕ) : Measure (freqSimplex d) :=
  Measure.comap Subtype.val μH[(d : ℝ) - 1]

/-- The **generator of the Λ-Fleming–Viot process**, for a finite measure `Λ`, with mutation
parameter `θ` and mutation matrix `M`, applied to a polynomial `p` in the type frequencies and
evaluated at `x` (Koskela, Jenkins and Spanò 2018, equation (1)):

`𝒢 p(x) = Λ{0} / 2 · ∑ᵢⱼ xᵢ (δᵢⱼ - xⱼ) ∂ᵢ∂ⱼ p(x) + θ / 2 · ∑ᵢⱼ xⱼ (Mⱼᵢ - δᵢⱼ) ∂ᵢ p(x)
  + ∫_{(0,1]} ∑ᵢ xᵢ (p((1 - r) x + r eᵢ) - p(x)) / r² Λ(dr)`,

where `eᵢ` is the `i`-th unit vector. The first term is the Wright–Fisher diffusion of the
Kingman part `Λ{0}`, the second the mutation drift, and the third the multiple-merger
reproduction events, in which a fraction `r` of the population is replaced by the offspring
of one individual, of type `i` with probability `xᵢ`. In this time unit a pair of lineages
coalesces at rate `Λ [0, 1]`, and mutations fall on each lineage at rate `θ / 2`, the library
convention (`Domains/Biology/README.md`); the source's mutation rate `θ` is this `θ / 2`. The
source writes `∑ᵢ` outside the integral; the sum is taken inside, where the integrand is
integrable for `x` in the simplex and every finite `Λ` (`integrableOn_jump`). -/
def generator (θ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (Λ : Measure I)
    (p : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) : ℝ :=
  Λ.real {0} / 2 * ∑ i, ∑ j, x i * ((if i = j then 1 else 0) - x j) *
      eval x (pderiv i (pderiv j p)) +
    θ / 2 * ∑ i, ∑ j, x j * (M j i - if i = j then 1 else 0) * eval x (pderiv i p) +
    ∫ r in Set.Ioi (0 : I),
      (∑ i, x i * (eval ((1 - (r : ℝ)) • x + (r : ℝ) • Pi.single i 1) p - eval x p)) /
        (r : ℝ) ^ 2 ∂Λ

/-- The polynomial `r ↦ p(x + r v)` of one variable. -/
private def affineRestrict (p : MvPolynomial (Fin d) ℝ) (x v : Fin d → ℝ) : Polynomial ℝ :=
  aeval (fun j => Polynomial.C (x j) + Polynomial.C (v j) * Polynomial.X) p

private lemma eval_affineRestrict (p : MvPolynomial (Fin d) ℝ) (x v : Fin d → ℝ) (r : ℝ) :
    (affineRestrict p x v).eval r = eval (x + r • v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [affineRestrict]
  | add p q hp hq =>
    simp only [affineRestrict, map_add, Polynomial.eval_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p n hp =>
    simp only [affineRestrict, map_mul, aeval_X, Polynomial.eval_mul] at hp ⊢
    rw [hp, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_C,
      Polynomial.eval_X, eval_X, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm (v n) r]

/-- The constant and linear coefficients of `r ↦ p(x + r v)`: `p(x)` and `∑ⱼ ∂ⱼ p(x) vⱼ`. -/
private lemma coeff_affineRestrict (p : MvPolynomial (Fin d) ℝ) (x v : Fin d → ℝ) :
    (affineRestrict p x v).coeff 0 = eval x p ∧
      (affineRestrict p x v).coeff 1 = ∑ j, eval x (pderiv j p) * v j := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [affineRestrict]
  | add p q hp hq =>
    simp only [affineRestrict, map_add, Polynomial.coeff_add] at hp hq ⊢
    refine ⟨by rw [hp.1, hq.1], ?_⟩
    rw [hp.2, hq.2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  | mul_X p n hp =>
    simp only [affineRestrict, map_mul, aeval_X] at hp ⊢
    set q := aeval (fun j => Polynomial.C (x j) + Polynomial.C (v j) * Polynomial.X) p
    have h0 : (q * (Polynomial.C (x n) + Polynomial.C (v n) * Polynomial.X)).coeff 0 =
        q.coeff 0 * x n := by
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
        Polynomial.coeff_mul_X_zero, add_zero]
    have h1 : (q * (Polynomial.C (x n) + Polynomial.C (v n) * Polynomial.X)).coeff 1 =
        q.coeff 1 * x n + q.coeff 0 * v n := by
      rw [mul_add, Polynomial.coeff_add, Polynomial.coeff_mul_C, ← mul_assoc,
        Polynomial.coeff_mul_X, Polynomial.coeff_mul_C]
    refine ⟨by rw [h0, hp.1, eval_X], ?_⟩
    rw [h1, hp.1, hp.2, Finset.sum_mul]
    have hd : ∀ j, eval x (pderiv j (p * X n)) * v j =
        eval x (pderiv j p) * v j * x n + eval x p * (Pi.single (M := fun _ => ℝ) j 1 n * v j) := by
      intro j
      rw [Derivation.leibniz, pderiv_X, smul_eq_mul, smul_eq_mul, eval_add, eval_mul, eval_mul,
        eval_X]
      by_cases hjn : j = n
      · subst hjn; simp; ring
      · simp [Ne.symm hjn]; ring
    simp_rw [hd, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simp [Pi.single_apply]

/- The jump part of the generator is a genuine integral. For `x` in the simplex and a
polynomial `p`, `r ↦ ∑ᵢ xᵢ (p((1 - r) x + r eᵢ) - p(x)) / r²` is integrable on `(0, 1]` for
every finite `Λ`: its numerator is a polynomial in `r` whose constant and linear coefficients
vanish, the latter because `∑ᵢ xᵢ (eᵢ - x) = 0` when `∑ᵢ xᵢ = 1`, so the quotient is a
polynomial in `r`, bounded on `[0, 1]`. (A comment rather than a docstring: this technical
lemma gets no page of its own.) -/
theorem integrableOn_jump (Λ : Measure I) [IsFiniteMeasure Λ] (p : MvPolynomial (Fin d) ℝ)
    {x : Fin d → ℝ} (hx : x ∈ freqSimplex d) :
    IntegrableOn (fun r : I =>
      (∑ i, x i * (eval ((1 - (r : ℝ)) • x + (r : ℝ) • Pi.single i 1) p - eval x p)) /
        (r : ℝ) ^ 2) (Set.Ioi 0) Λ := by
  classical
  set v : Fin d → Fin d → ℝ := fun i => Pi.single i 1 - x
  set N : Polynomial ℝ := ∑ i, Polynomial.C (x i) *
    (affineRestrict p x (v i) - Polynomial.C (eval x p))
  have hN0 : N.coeff 0 = 0 := by
    simp [N, (coeff_affineRestrict p x _).1]
  have hN1 : N.coeff 1 = 0 := by
    have h1 : N.coeff 1 = ∑ i, x i * ∑ j, eval x (pderiv j p) * v i j := by
      simp only [N, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C, (coeff_affineRestrict p x _).2]
      simp
    rw [h1]
    simp only [v, Pi.sub_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    set c := eval x (pderiv j p)
    have hs : ∑ i, x i * (c * (Pi.single i (1 : ℝ) : Fin d → ℝ) j) = c * x j := by
      rw [Finset.sum_eq_single j (fun i _ hij => by simp [hij]) (by simp)]
      simp only [Pi.single_eq_same, mul_one]
      ring
    have hi : ∀ i, x i * (c * ((Pi.single i (1 : ℝ) : Fin d → ℝ) j - x j)) =
        x i * (c * (Pi.single i (1 : ℝ) : Fin d → ℝ) j) - c * x j * x i := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.2,
      hs, mul_one, sub_self]
  obtain ⟨R, hR⟩ : Polynomial.X ^ 2 ∣ N := by
    rw [Polynomial.X_pow_dvd_iff]
    intro k hk
    interval_cases k
    · exact hN0
    · exact hN1
  have hbound : IntegrableOn (fun r : I => R.eval (r : ℝ)) (Set.Ioi 0) Λ :=
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun r : I => R.eval (r : ℝ), R.continuous.comp continuous_subtype_val⟩).integrable
        Λ |>.integrableOn
  refine hbound.congr_fun (fun r hr => ?_) measurableSet_Ioi
  have hr0 : (r : ℝ) ≠ 0 := (show (0 : ℝ) < r from hr).ne'
  have hnum : ∑ i, x i * (eval ((1 - (r : ℝ)) • x + (r : ℝ) • Pi.single i 1) p - eval x p) =
      N.eval (r : ℝ) := by
    simp only [N, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_sub, eval_affineRestrict]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hpt : (1 - (r : ℝ)) • x + (r : ℝ) • Pi.single i 1 = x + (r : ℝ) • v i := by
      funext j
      simp only [v, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    rw [hpt]
  rw [hnum, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hr0)]

/-- `κ` is the **transition semigroup of the Λ-Fleming–Viot process**, for a finite measure
`Λ`, with mutation parameter `θ` (mutations at rate `θ / 2` per lineage, as in `generator`) and
mutation matrix `M`: for `t ≥ 0`, `κ t x` is the law at time `t` of the process started at `x`,
that is `P_t f(x) = ∫ f d(κ t x)` (Koskela, Jenkins and Spanò 2018, Section 2). It is
characterized by its generator (`generator`) on polynomials: each `κ t` (`t ≥ 0`) is a Markov
kernel, `κ 0 x = δₓ`, and for every polynomial `p` and every `x`, the moment
`t ↦ ∫ p d(κ t x)` has derivative `∫ 𝒢 p d(κ t x)` on `[0, ∞)` (Dynkin's formula for the
process, that is the Kolmogorov forward equation `P_t' = P_t 𝒢` on polynomials).

Remark, not proved here: for a finite `Λ` these conditions determine `κ t x` for `t ≥ 0`.
`𝒢` maps the polynomial functions on the simplex of degree at most `n` to themselves, so the
moments of `κ t x` of degree at most `n` solve a linear system of differential equations with
initial values the moments of `δₓ`, and the moments determine a measure on the compact
simplex. Values at `t < 0` are not constrained. -/
structure IsTransitionSemigroup (θ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) (Λ : Measure I)
    (κ : ℝ → Kernel (freqSimplex d) (freqSimplex d)) : Prop where
  /-- Each `κ t`, `t ≥ 0`, is a Markov kernel. -/
  isMarkovKernel : ∀ t, 0 ≤ t → IsMarkovKernel (κ t)
  /-- The process starts where it is started. -/
  apply_zero : ∀ x, κ 0 x = Measure.dirac x
  /-- Dynkin's formula for polynomial test functions. -/
  hasDerivWithinAt : ∀ (p : MvPolynomial (Fin d) ℝ) (x : freqSimplex d) (t : ℝ), 0 ≤ t →
    HasDerivWithinAt (fun s => ∫ y, eval (y : Fin d → ℝ) p ∂(κ s x))
      (∫ y, generator θ M Λ p y ∂(κ t x)) (Set.Ici 0) t

/-- The **type counts** of the first `n` sampled individuals, whose types are `ξ 0, ξ 1, …`:
`sampleCounts ξ n i` is the number of `j < n` with `ξ j = i`. -/
def sampleCounts (ξ : ℕ → Fin d) (n : ℕ) (i : Fin d) : ℕ :=
  ((Finset.range n).filter fun j => ξ j = i).card

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Sampling individuals from a population at one time.** `X` is the vector of type
frequencies of the population, with law `μ`, and `ξ j` is the type of the `j`-th sampled
individual: given `X`, the `ξ j` are independent with `P(ξ j = i | X) = Xᵢ`. In terms of the
joint law: for every `n`, every assignment `t` of types and every measurable `B`,
`P(X ∈ B, ξ j = t j for all j < n) = ∫_B ∏_{j<n} x_{t j} μ(dx)`. -/
def IsTypeSample (μ : Measure (freqSimplex d)) (X : Ω → freqSimplex d) (ξ : ℕ → Ω → Fin d)
    (P : Measure Ω) : Prop :=
  Measurable X ∧ (∀ j, Measurable (ξ j)) ∧
    ∀ (n : ℕ) (t : ℕ → Fin d) (B : Set (freqSimplex d)), MeasurableSet B →
      P (X ⁻¹' B ∩ {ω | ∀ j < n, ξ j ω = t j}) =
        ∫⁻ x in B, ∏ j ∈ Finset.range n, ENNReal.ofReal ((x : Fin d → ℝ) (t j)) ∂μ

/-- The **likelihood of the type counts** `c` of a sample of size `n = ∑ᵢ cᵢ` from a population
whose type frequencies have law `μ`: `E[q(c | X)]`, with `q(c | x) = n! / ∏ᵢ cᵢ! ∏ᵢ xᵢ^{cᵢ}`
the multinomial probability (Koskela, Jenkins and Spanò 2018, proof of Theorem 1). For the
stationary law of the Λ-Fleming–Viot process it is, by moment duality, the probability
`P^Λ_n(c)` that the Λ-coalescent with mutation gives the counts `c`. -/
def sampleLikelihood (μ : Measure (freqSimplex d)) (c : Fin d → ℕ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (multinomialReal (∑ i, c i) (x : Fin d → ℝ) c) ∂μ

/-- The **posterior** `Q(A | c)` of a set `A` of measures `Λ`, for the prior `Q` and the
likelihood `sampleLikelihood (μ Λ) c` of the type counts `c`, where `μ Λ` is the law of the
type frequencies under `Λ`: `Q(A | c) = ∫_A P^Λ(c) Q(dΛ) / ∫ P^Λ(c) Q(dΛ)` (Koskela, Jenkins
and Spanò 2018, Section 3). It is `0` when the denominator is `0` (`ENNReal` division). -/
def samplePosterior (Q : Measure (Measure I)) (μ : Measure I → Measure (freqSimplex d))
    (c : Fin d → ℕ) (A : Set (Measure I)) : ℝ≥0∞ :=
  (∫⁻ Λ in A, sampleLikelihood (μ Λ) c ∂Q) / ∫⁻ Λ, sampleLikelihood (μ Λ) c ∂Q

end Domains.Biology.PopulationGenetics.Coalescent.LambdaFlemingViot

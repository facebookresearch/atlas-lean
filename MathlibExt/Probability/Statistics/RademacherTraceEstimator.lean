/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.BooleanCube
public import MathlibExt.Analysis.Matrix.TraceSamplingBounds
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import MathlibExt.Probability.MonteCarloRate

/-!
# Rademacher sampling of quadratic forms

For independent uniform signs the diagonal part of a quadratic form is constant. Its
fluctuations are a linear combination of distinct degree-two Boolean cube characters.
Their orthogonality gives the exact variance in Martinsson and Tropp, *Randomized numerical
linear algebra: foundations and algorithms*, §4.2, Example 4.2.

The sign estimator is due to M. F. Hutchinson, *A stochastic estimator of the trace of the
influence matrix for Laplacian smoothing splines*, Comm. Statist. Simulation Comput. 18 (1989),
1059–1076, https://doi.org/10.1080/03610918908812806. For the Gaussian counterpart see D. A.
Girard, *A fast “Monte-Carlo cross-validation” procedure for large least squares problems with
noisy data*, Numer. Math. 56 (1989), 1–23, https://doi.org/10.1007/BF01395775.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory.TraceSampling

open MeasureTheory Matrix BooleanCube
open scoped ENNReal ProbabilityTheory

variable {n k : ℕ}

/-- **Strict upper-triangular sum.** For `f : Fin n → Fin n → ℝ`, `upperSum f` is the
sum of `f i j` over all ordered pairs `0 ≤ i < j < n`.

Source: derived here. -/
def upperSum (f : Fin n → Fin n → ℝ) : ℝ :=
  ∑ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), f p.1 p.2

/-- **Splitting a symmetric double sum.** If a real array on `Fin n` satisfies
`f i j = f j i` for every `i, j`, then `∑ i, ∑ j, f i j = (∑ i, f i i) + 2 * upperSum f`.

Source: derived here. -/
theorem sum_split (f : Fin n → Fin n → ℝ) (hs : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j, f i j = ∑ i, f i i + 2 * upperSum f := by
  let u (i j : Fin n) := if i < j then f i j else 0
  have h (i j : Fin n) : f i j = (if i = j then f i j else 0) + u i j + u j i := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [u, hij, hij.ne, hij.asymm]
    · simp [u]
    · simp [u, hji, hji.ne', hji.asymm, hs]
  have hu : upperSum f = ∑ i, ∑ j, u i j := by
    rw [upperSum, Finset.sum_filter, Fintype.sum_prod_type]
  calc
    _ = ∑ i, ∑ j, ((if i = j then f i j else 0) + u i j + u j i) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h i j
    _ = _ := by
      simp only [Finset.sum_add_distrib]
      rw [hu, Finset.sum_comm (f := fun i j => u j i)]
      simp
      ring

/-- **Law of a Rademacher probe.** On `Fin n → Bool`, `signLaw n` is the product of `n`
Bernoulli laws, each assigning mass `1/2` to each bit. Signs use `true ↦ 1` and `false ↦ -1`.

Source: Hutchinson (1989), doi:10.1080/03610918908812806; Boolean encoding derived here. -/
abbrev signLaw (n : ℕ) : Measure (BoolCube n) :=
  Measure.pi fun _ : Fin n => bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- **One sign quadratic form.** For a real `n × n` matrix `A` and a bit vector `x`, set
`z i = cubeVal (x i)`. Then `signSample A x` is the scalar `zᵀ A z`.

Source: Hutchinson (1989), doi:10.1080/03610918908812806. -/
def signSample (A : Matrix (Fin n) (Fin n) ℝ) (x : BoolCube n) : ℝ :=
  (cubeVal ∘ x) ⬝ᵥ A *ᵥ (cubeVal ∘ x)

private theorem integral_signLaw (f : BoolCube n → ℝ) :
    (∫ x, f x ∂signLaw n) = ((2 : ℝ) ^ n)⁻¹ * ∑ x, f x := by
  let p : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
  have hb (b : Bool) : (bernoulliMeasure true false p).real {b} = 1 / 2 := by
    cases b <;> norm_num [bernoulliMeasure_real_apply _ (measurableSet_singleton _), p,
      unitInterval.symm]
  rw [integral_fintype .of_finite, Finset.mul_sum]
  congr 1 with x
  have h : (signLaw n).real {x} = ((2 : ℝ) ^ n)⁻¹ := by
    simp only [signLaw, Measure.real, Measure.pi_singleton, ENNReal.toReal_prod]
    change (∏ i, (bernoulliMeasure true false p).real {x i}) = _
    simp [hb, one_div]
  simp [h]

private abbrev Edge (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

private def coords (p : Edge n) : Finset (Fin n) := {p.val.1, p.val.2}

private theorem coords_injective : Function.Injective (coords (n := n)) := by
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨u, v⟩, huv⟩ he
  change i < j at hij
  change u < v at huv
  change ({i, j} : Finset _) = {u, v} at he
  have hi : i ∈ ({u, v} : Finset _) := he ▸ Finset.mem_insert_self i {j}
  have hj : j ∈ ({u, v} : Finset _) := he ▸ (by simp : j ∈ ({i, j} : Finset _))
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> first | rfl | omega

private theorem edgeSum (f : Fin n → Fin n → ℝ) : upperSum f = ∑ p : Edge n, f p.1.1 p.1.2 :=
  Finset.sum_subtype _ (by simp) _

private def fluctuation (A : Matrix (Fin n) (Fin n) ℝ) (x : BoolCube n) : ℝ :=
  ∑ p : Edge n, A p.1.1 p.1.2 * cubeChi n (coords p) x

private theorem sample_split {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsSymm) (x : BoolCube n) :
    signSample A x = A.trace + 2 * fluctuation A x := by
  let f (i j : Fin n) := A i j * (cubeVal (x i) * cubeVal (x j))
  have hs (i j) : f i j = f j i := by simp only [f, h.apply j i]; ring
  calc
    signSample A x = ∑ i, ∑ j, f i j := by
      simp only [signSample, Matrix.mulVec, dotProduct, Function.comp_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by dsimp [f]; ring
    _ = _ := by
      rw [sum_split f hs, edgeSum]
      congr 1
      · simp [f, Matrix.trace]
      · congr 1
        exact Finset.sum_congr rfl fun p _ => by simp [f, coords, cubeChi, p.property.ne]

private theorem mean_fluctuation (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ x, fluctuation A x ∂signLaw n) = 0 := by
  simp only [fluctuation]
  rw [integral_finsetSum _ fun _ _ => Integrable.of_finite]
  apply Finset.sum_eq_zero
  intro p _
  rw [integral_const_mul, integral_signLaw, sum_cubeChi_eq_ite]
  simp [coords]

private theorem integral_char_pair (p q : Edge n) :
    (∫ x, cubeChi n (coords p) x * cubeChi n (coords q) x ∂signLaw n) =
      if p = q then 1 else 0 := by
  rw [integral_signLaw, sum_cubeChi_mul_cubeChi_eq_ite]
  by_cases h : p = q <;> simp [coords_injective.eq_iff, h]

private theorem second_fluctuation (A : Matrix (Fin n) (Fin n) ℝ) :
    (∫ x, fluctuation A x ^ 2 ∂signLaw n) = upperSum (fun i j => A i j ^ 2) := by
  let a (p : Edge n) := A p.1.1 p.1.2
  let χ (p : Edge n) := cubeChi n (coords p)
  have hex (x) : fluctuation A x ^ 2 = ∑ p, ∑ q, (a p * a q) * (χ p x * χ q x) := by
    simp only [fluctuation, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by dsimp [a, χ]; ring
  simp_rw [hex, integral_finsetSum _ fun _ _ => Integrable.of_finite, integral_const_mul]
  simp [χ, integral_char_pair, mul_ite, edgeSum, a, sq]

/-- **Moments of one Rademacher quadratic form.** For a symmetric real `n × n` matrix `A`
and independent uniform signs `zᵢ`, `E[zᵀ A z] = tr A` and `Var(zᵀ A z) = 4 ∑_{i<j} Aᵢⱼ²`.
Positive semidefiniteness is not assumed.

Source: Hutchinson (1989), doi:10.1080/03610918908812806; Martinsson and Tropp, Example 4.2. -/
theorem signSample_moments {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsSymm) :
    (∫ x, signSample A x ∂signLaw n) = A.trace ∧
      Var[signSample A; signLaw n] = 4 * upperSum (fun i j => A i j ^ 2) := by
  have hfun : signSample A = fun x => A.trace + 2 * fluctuation A x := funext (sample_split h)
  have hm : MemLp (fluctuation A) 2 (signLaw n) :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 .of_finite
  constructor
  · simp_rw [hfun]
    rw [integral_add .of_finite .of_finite, integral_const_mul, mean_fluctuation]
    simp
  · rw [hfun, variance_const_add (measurable_of_finite _).aestronglyMeasurable,
      variance_const_mul, variance_eq_sub hm]
    change 2 ^ 2 * ((∫ x, fluctuation A x ^ 2 ∂signLaw n) - _ ^ 2) = _
    rw [second_fluctuation, mean_fluctuation]
    ring

/-- **Moments of the average of Rademacher probes.** If `A` is a symmetric real `n × n`
matrix and `k > 0`, average `zᵀ A z` over `k` independent draws from the product law of fair
signs. The mean is `tr A`, and the variance is `(4/k) ∑_{i<j} Aᵢⱼ²`.

Source: Hutchinson (1989), doi:10.1080/03610918908812806; averaging follows from the
sample-mean identities. -/
theorem rademacher_moments {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsSymm) (hk : 0 < k) :
    let R := fun x : Fin k → BoolCube n => (∑ b, signSample A (x b)) / (k : ℝ)
    let P := Measure.pi fun _ : Fin k => signLaw n
    (∫ x, R x ∂P) = A.trace ∧ Var[R; P] = 4 / k * upperSum (fun i j => A i j ^ 2) := by
  intro R P
  let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let X (b : Fin k) (x : Fin k → BoolCube n) := signSample A (x b)
  have hm := (measurable_of_finite (signSample A)).aemeasurable (μ := signLaw n)
  have hf := hasLaw_map hm
  have hd (b : Fin k) : IdentDistrib (X b) (signSample A) P (signLaw n) :=
    (hf.comp (measurePreserving_eval (fun _ : Fin k => signLaw n) b).hasLaw).identDistrib hf
  obtain ⟨he, hv⟩ := signSample_moments h
  constructor
  · simpa only [Fintype.card_fin] using MathlibExt.Probability.integral_sample_mean (X := X)
      (fun _ => Integrable.of_finite) (fun b => (hd b).integral_eq.trans he)
  · have hvar := MathlibExt.Probability.variance_sample_mean (X := X)
        (μ := P) (fun _ => MemLp.of_discrete)
        (iIndepFun_pi (μ := fun _ : Fin k => signLaw n) (X := fun _ => signSample A) (fun _ => hm))
        (fun b => (hd b).variance_eq.trans hv)
    rw [Fintype.card_fin] at hvar
    exact hvar.trans (by ring)

end ProbabilityTheory.TraceSampling

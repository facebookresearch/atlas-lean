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

/-!
# Rademacher sampling of quadratic forms

For independent uniform signs the diagonal part of a quadratic form is constant. Its
fluctuations are a linear combination of distinct degree-two Boolean cube characters.
Their orthogonality gives the exact variance in Martinsson and Tropp, *Randomized numerical
linear algebra: foundations and algorithms*, §4.2, Example 4.2.
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory.TraceSampling

open MeasureTheory Matrix BooleanCube
open Matrix.TraceSampling
open scoped ENNReal ProbabilityTheory

variable {n k : ℕ}

/-- The product law of independent fair bits, encoded as signs by `BooleanCube.cubeVal`. -/
abbrev signLaw (n : ℕ) : Measure (BoolCube n) :=
  Measure.pi fun _ : Fin n => bernoulliMeasure true false ⟨1 / 2, by constructor <;> norm_num⟩

/-- One Rademacher sample of the trace, computed by applying the matrix to the sign vector. -/
def signSample (A : Matrix (Fin n) (Fin n) ℝ) (x : BoolCube n) : ℝ :=
  (cubeVal ∘ x) ⬝ᵥ A *ᵥ (cubeVal ∘ x)

/-- Average of a statistic over `k` samples. The accuracy theorems assume `k > 0`. -/
def average {α : Type*} (k : ℕ) (f : α → ℝ) (x : Fin k → α) : ℝ :=
  (k : ℝ)⁻¹ * ∑ b, f (x b)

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

/-- Mean and variance of one Rademacher quadratic form, without a definiteness assumption. -/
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

/-- Averaging independent samples preserves the mean and divides the variance by `k`. -/
theorem average_moments {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P]
    {f : α → ℝ} (hf : MemLp f 2 P) (hk : 0 < k) :
    (∫ x, average k f x ∂Measure.pi (fun _ : Fin k => P)) = (∫ x, f x ∂P) ∧
      Var[average k f; Measure.pi (fun _ : Fin k => P)] = Var[f; P] / k := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  let law (b : Fin k) := (measurePreserving_eval (fun _ : Fin k => P) b).hasLaw
  have hi := hf.integrable (by norm_num)
  constructor
  · simp only [average, integral_const_mul]
    rw [integral_finsetSum _ fun b _ => (law b).integrable_fun_comp hi]
    have he (b : Fin k) : (∫ x, f (x b) ∂Measure.pi (fun _ : Fin k => P)) = ∫ t, f t ∂P :=
      (law b).integral_comp hf.aestronglyMeasurable
    simp [he, hk']
  · change variance (fun x : Fin k → α => (k : ℝ)⁻¹ * ∑ b, f (x b))
        (Measure.pi fun _ : Fin k => P) = _
    rw [variance_const_mul]
    have he : (fun x : Fin k → α => ∑ b, f (x b)) = ∑ b, fun x => f (x b) := by ext; simp
    rw [he, variance_sum_pi (μ := fun _ : Fin k => P) (X := fun _ => f) (fun _ => hf)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- Exact moments for independent Rademacher probes of a symmetric matrix. -/
theorem rademacher_moments {A : Matrix (Fin n) (Fin n) ℝ} (h : A.IsSymm) (hk : 0 < k) :
    (∫ x, average k (signSample A) x ∂Measure.pi (fun _ : Fin k => signLaw n)) = A.trace ∧
      Var[average k (signSample A); Measure.pi (fun _ : Fin k => signLaw n)] =
        4 / k * upperSum (fun i j => A i j ^ 2) := by
  have hm : MemLp (signSample A) 2 (signLaw n) :=
    (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2 .of_finite
  obtain ⟨he, hv⟩ := average_moments _ hm hk
  exact ⟨he.trans (signSample_moments h).1, by rw [hv, (signSample_moments h).2]; ring⟩

end ProbabilityTheory.TraceSampling

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.Moments.Variance

/-!
# Moments transported along a path of transition kernels

Composition is in sampling order: the head of the list is the first transition.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory.Kernel

/-- For kernels on a measurable state space indexed by edge labels, compose the kernels of a
finite path in sampling order. The empty path preserves its starting state (the Dirac kernel).

Sources: Mary-Huard and Balding (2023), supplementary text S1, Lemma 1;
https://doi.org/10.1371/journal.pgen.1010054.s001. General kernel formulation derived here. -/
noncomputable def pathKernel {ι S : Type*} [MeasurableSpace S] (K : ι → Kernel S S) :
    List ι → Kernel S S
  | [] => Kernel.id
  | i :: tail => pathKernel K tail ∘ₖ K i

/-- A finite path of Markov transitions on a measurable space is a Markov transition,
including the empty path.

Sources: Mathlib, `IsMarkovKernel.comp` and the identity kernel instance. -/
instance instIsMarkovKernelPath {ι S : Type*} [MeasurableSpace S] (K : ι → Kernel S S)
    [∀ i, IsMarkovKernel (K i)] (path : List ι) : IsMarkovKernel (pathKernel K path) := by
  induction path with
  | nil => change IsMarkovKernel Kernel.id; infer_instance
  | cons i tail ih =>
    let _ := ih
    change IsMarkovKernel (pathKernel K tail ∘ₖ K i)
    infer_instance

/-- If a bounded measurable real observable on a measurable state space is an eigenfunction
of every edge's Markov expectation, then its expected terminal value from any starting point
is its initial value times the product of the successive eigenvalues (one for the empty path).

Sources: Mary-Huard and Balding (2023), S1, Lemma 1, doi:10.1371/journal.pgen.1010054.s001;
the bounded-observable eigenfunction formulation is derived here. -/
theorem integral_pathKernel_of_eigen {ι S : Type*} [MeasurableSpace S] (K : ι → Kernel S S)
    [∀ i, IsMarkovKernel (K i)] (a : ι → ℝ) (f : S → ℝ) (hf : Measurable f)
    {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) (he : ∀ i x, (∫ y, f y ∂K i x) = a i * f x)
    (path : List ι) (x : S) :
    (∫ y, f y ∂pathKernel K path x) = (path.map a).prod * f x := by
  induction path generalizing x with
  | nil => simp [pathKernel, Kernel.id_apply, integral_dirac' f x hf.stronglyMeasurable]
  | cons i tail ih =>
    have hi : Integrable f (pathKernel K (i :: tail) x) :=
      (MemLp.of_bound (p := 1) hf.aestronglyMeasurable C (.of_forall hb)).integrable le_rfl
    change (∫ y, f y ∂(pathKernel K tail ∘ₖ K i) x) = _
    rw [Kernel.integral_comp hi]
    simp_rw [ih]
    rw [integral_const_mul, he]
    simp [mul_left_comm, mul_assoc]

/-- Suppose a probability kernel has two square-integrable real observables with a common
conditional mean `h x` and zero covariance at every state `x`. For any measure `μ` on the states,
the iterated integral of `f y * g y`, first under `K x` and then under `μ`, equals the integral
of `h x ^ 2` under `μ`. This equality of totalized integrals needs no outer integrability.
When `μ` is a probability law and `f * g` is integrable under the mixture, the iterated integral
is the mixture's mixed second moment. No independence of the observables is needed.

Sources: Mary-Huard and Balding (2023), S1, proof of Theorem 1, Eq. (12),
https://doi.org/10.1371/journal.pgen.1010054.s001. -/
theorem integral_mixedMoment_of_covariance_zero {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (K : Kernel S T) [IsMarkovKernel K] (μ : Measure S)
    (f g : T → ℝ) (h : S → ℝ) (hf : ∀ x, MemLp f 2 (K x)) (hg : ∀ x, MemLp g 2 (K x))
    (hmf : ∀ x, (∫ y, f y ∂K x) = h x) (hmg : ∀ x, (∫ y, g y ∂K x) = h x)
    (hc : ∀ x, covariance f g (K x) = 0) :
    (∫ x, ∫ y, f y * g y ∂K x ∂μ) = ∫ x, h x ^ 2 ∂μ := by
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  have hx := hc x
  rw [covariance_eq_sub (hf x) (hg x), hmf x, hmg x, sub_eq_zero] at hx
  simpa only [Pi.mul_apply, pow_two] using hx

end ProbabilityTheory.Kernel

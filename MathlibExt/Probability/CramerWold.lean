/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Probability.CramerWold

@[expose] public section

section
open MeasureTheory ProbabilityTheory
open scoped Topology

namespace MathlibExt.Probability.CramerWoldWanted

/-!
# Cramér–Wold device

If every linear projection `⟪t, X n⟫` of a sequence of random vectors in `ℝ^d` converges in
distribution to `⟪t, Z⟫`, then `X n` converges in distribution to `Z`.
-/

/-- A map `f` into `EuclideanSpace ℝ (Fin d)` is a.e.-measurable with respect to a measure `ν`
if its inner product `⟪t, f a⟫` with every vector `t` is a.e.-measurable with respect to `ν`. -/
private lemma aemeasurable_of_forall_inner {d : ℕ} {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ t, AEMeasurable (fun a => @inner ℝ (EuclideanSpace ℝ (Fin d)) _ t (f a)) ν) :
    AEMeasurable f ν := by
  have hcoord : ∀ i, AEMeasurable (fun a => f a i) ν := by
    intro i
    have heq : (fun a => f a i)
        = (fun a => @inner ℝ (EuclideanSpace ℝ (Fin d)) _ (EuclideanSpace.single i 1) (f a)) := by
      funext a
      rw [EuclideanSpace.inner_single_left]
      simp
    rw [heq]
    exact hf (EuclideanSpace.single i 1)
  have hpi : AEMeasurable (fun a => (f a).ofLp) ν :=
    (aemeasurable_pi_iff (δ := Fin d) (X := fun _ => ℝ)).mpr hcoord
  have heq : f = (WithLp.toLp 2) ∘ (fun a => (f a).ofLp) := rfl
  rw [heq]
  exact (WithLp.measurable_toLp 2 _).comp_aemeasurable hpi

/--
**Cramér–Wold device.** Let $d$ be a natural number, let $(\Omega, \mu)$ and $(\Omega', \mu')$
be probability spaces, and let $X_n : \Omega \to \mathbb{R}^d$ for $n \in \mathbb{N}$ and
$Z : \Omega' \to \mathbb{R}^d$ be maps, where $\mathbb{R}^d$ carries the Euclidean inner product.
If for every $t \in \mathbb{R}^d$ the real-valued maps $\langle t, X_n \rangle$ converge in
distribution to $\langle t, Z \rangle$ as $n \to \infty$, then $X_n$ converges in distribution
to $Z$ as $n \to \infty$.

Here convergence in distribution means that every $X_n$ and the limit are almost everywhere
measurable and their laws converge weakly as probability measures.

Proves `Wanted` entry `cramer_wold_device`.

Source: H. Cramér and H. Wold, "Some Theorems on Distribution Functions", Journal of the London
Mathematical Society s1-11 (1936), 290–294, DOI 10.1112/jlms/s1-11.4.290.
-/
theorem cramer_wold_device
    {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (Z : Ω' → EuclideanSpace ℝ (Fin d))
    (h : ∀ t : EuclideanSpace ℝ (Fin d),
      TendstoInDistribution
        (fun n (ω : Ω) => @inner ℝ (EuclideanSpace ℝ (Fin d)) _ t (X n ω))
        Filter.atTop
        (fun ω' => @inner ℝ (EuclideanSpace ℝ (Fin d)) _ t (Z ω'))
        (fun _ => μ) μ') :
    TendstoInDistribution X Filter.atTop Z (fun _ => μ) μ' := by
  have hZ : AEMeasurable Z μ' :=
    aemeasurable_of_forall_inner (fun t => (h t).aemeasurable_limit)
  have hX : ∀ n, AEMeasurable (X n) μ :=
    fun n => aemeasurable_of_forall_inner (fun t => (h t).forall_aemeasurable n)
  refine TendstoInDistribution.of_inner hZ hX fun t => ?_
  have ht := h t
  refine ht.congr
    (fun n => Filter.Eventually.of_forall (fun ω => real_inner_comm (X n ω) t))
    (Filter.Eventually.of_forall (fun ω' => real_inner_comm (Z ω') t))

end MathlibExt.Probability.CramerWoldWanted

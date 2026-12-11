/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Bounded sequences in a Hilbert space have weakly convergent subsequences

Let $(x_n)$ lie in the closed unit ball of a Hilbert space $H$. On the closed span $M$ of the
$x_n$, which is separable, the functionals $\langle x_n,\cdot\rangle$ lie in the unit ball of
$M^*$, so the sequential Banach–Alaoglu theorem gives a weak-* convergent subsequence. By the
Riesz representation theorem its limit is $\langle z,\cdot\rangle$ with $z\in M$, $\|z\|\le1$.
For $y\in H$, $\langle x_n,y\rangle=\langle x_n,Py\rangle$ and
$\langle z,y\rangle=\langle z,Py\rangle$ with $P$ the orthogonal projection onto $M$, so
$x_{n_j}\to z$ weakly in $H$.
-/

public section

open Filter Topology InnerProductSpace

namespace WeakSequentialCompactness

variable {𝕜 : Type*} [RCLike 𝕜] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
  [CompleteSpace H]

/-- **Bounded sequences in a Hilbert space have weakly convergent subsequences.** If $(x_n)$ is a
sequence in a Hilbert space $H$ with $\sup_n\|x_n\|\le1$, then there are a subsequence
$(x_{n_j})$ and $z\in H$ with $\|z\|\le1$ such that $\langle x_{n_j},y\rangle\to\langle z,y\rangle$
for every $y\in H$.

Source: posed as an exercise in Richard F. Bass, *Real Analysis for Graduate Students*, version
5.0, Exercise 19.7, p. 215, https://bass.math.uconn.edu/. The proof is derived here. -/
theorem exists_subseq_tendsto_inner (x : ℕ → H) (hx : ∀ n, ‖x n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ z : H, ‖z‖ ≤ 1 ∧
      ∀ y, Tendsto (fun j ↦ inner 𝕜 (x (φ j)) y) atTop (𝓝 (inner 𝕜 z y)) := by
  set M : Submodule 𝕜 H := (Submodule.span 𝕜 (Set.range x)).topologicalClosure
  have hxM : ∀ n, x n ∈ M := fun n ↦
    (Submodule.span 𝕜 (Set.range x)).le_topologicalClosure (Submodule.subset_span ⟨n, rfl⟩)
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have : TopologicalSpace.SeparableSpace M := by
    have hsep : TopologicalSpace.IsSeparable (M : Set H) :=
      ((Set.countable_range x).isSeparable.span).closure
    exact hsep.separableSpace
  -- the functionals `⟪x n, ·⟫` on `M`, in the weak-* closed unit ball
  set ψ : ℕ → WeakDual 𝕜 M := fun n ↦ innerSL 𝕜 (⟨x n, hxM n⟩ : M)
  have hψ : ∀ n, ψ n ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 1 := fun n ↦ by
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
    change ‖innerSL 𝕜 (⟨x n, hxM n⟩ : M)‖ ≤ 1
    rw [innerSL_apply_norm]
    exact hx n
  obtain ⟨ψ₀, hψ₀, φ, hφ, hlim⟩ := WeakDual.isSeqCompact_closedBall (𝕜 := 𝕜) (E := M)
    (0 : StrongDual 𝕜 M) 1 hψ
  -- Riesz representation of the limit
  set z₀ : M := (toDual 𝕜 M).symm (WeakDual.toStrongDual ψ₀)
  refine ⟨φ, hφ, z₀, ?_, fun y ↦ ?_⟩
  · simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hψ₀
    rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
    exact hψ₀
  · -- reduce to the projection of `y` onto `M`
    set p := M.orthogonalProjectionOnto y
    have hpt := (tendsto_iff_forall_eval_tendsto_topDualPairing.mp hlim) p
    have h1 : ∀ j, inner 𝕜 (x (φ j)) y = topDualPairing 𝕜 M (ψ (φ j)) p := fun j ↦ by
      change _ = inner 𝕜 (⟨x (φ j), hxM (φ j)⟩ : M) p
      rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    have h2 : inner 𝕜 (z₀ : H) y = topDualPairing 𝕜 M ψ₀ p := by
      change _ = WeakDual.toStrongDual ψ₀ p
      rw [← toDual_symm_apply, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
    simp_rw [h1, h2]
    exact hpt

end WeakSequentialCompactness

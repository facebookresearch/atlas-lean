/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import MathlibExt.LinearAlgebra.Matrix.SplittingIteration
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Abel
import MathlibExt.LinearAlgebra.Matrix.MatrixPowersDecay

/-!
# Convergence of stationary iterations

`WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence`,
declared in this module under its full name, proves the spectral-radius criterion for affine
stationary iterations and nonsingular splittings, the exact error identity, and the bound by every
complex algebra norm.
The matrix index set may be empty.

## Main results

* `WantedExt.Analysis.StationaryIterationConvergenceWanted.stationary_iteration_convergence`

## References

* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
  §4.2.1, equation (4.30), Theorem 4.1 and Corollary 4.2.
  <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>
* J. W. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024,
  Lecture 12, *Splitting Methods*, 12 November 2024, splitting criterion and operator-norm lemmas.
  <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>
* Chi-Kwong Li, *Math 408: Advanced Linear Algebra*, Chapter 5, “Norms on matrices”,
  spectral-radius theorem (a), for all submultiplicative matrix norms.
  <https://www.math.wm.edu/~ckli/Courses/408/408note-5.pdf>
-/

@[expose] public section

private theorem algebra_norm_bound {A : Type*} [Ring A] [Algebra ℂ A] [FiniteDimensional ℂ A]
    (a : A) (p : AlgebraNorm ℂ A) : spectralRadius ℂ a ≤ ENNReal.ofReal (p a) := by
  let := p.toRingNorm.toNormedRing
  let : NormedSpace ℂ A := { norm_smul_le := fun c x ↦ (p.smul' c x).le }
  have := FiniteDimensional.completeSpace ℂ A
  convert spectralRadius_le_nnNorm (𝕜 := ℂ) a using 1
  change ENNReal.ofReal (↑‖a‖₊ : ℝ) = ↑‖a‖₊
  exact ENNReal.ofReal_coe_nnreal

open Filter
open scoped Matrix.Norms.Operator Topology

namespace MathlibExt.Analysis.StationaryIterationConvergence

private theorem iteration_difference {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (f x y : ι → ℂ) (k : ℕ) :
    (fun z ↦ G.mulVec z + f)^[k] x - (fun z ↦ G.mulVec z + f)^[k] y =
      (G ^ k).mulVec (x - y) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc
      G.mulVec ((fun z ↦ G.mulVec z + f)^[k] x) + f -
          (G.mulVec ((fun z ↦ G.mulVec z + f)^[k] y) + f) =
          G.mulVec ((fun z ↦ G.mulVec z + f)^[k] x -
            (fun z ↦ G.mulVec z + f)^[k] y) := by
        rw [Matrix.mulVec_sub]
        abel
      _ = (G ^ (k + 1)).mulVec (x - y) := by
        rw [ih, pow_succ', Matrix.mulVec_mulVec]

private theorem iteration_error {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (f xstar x₀ : ι → ℂ) (hx : xstar = G.mulVec xstar + f)
    (k : ℕ) : (fun x ↦ G.mulVec x + f)^[k] x₀ - xstar =
      (G ^ k).mulVec (x₀ - xstar) := by
  have hiter : (fun x ↦ G.mulVec x + f)^[k] xstar = xstar :=
    Function.IsFixedPt.iterate (f := fun x : ι → ℂ ↦ G.mulVec x + f) hx.symm k
  simpa only [hiter] using iteration_difference G f x₀ xstar k

private theorem forward {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (h : spectralRadius ℂ G < 1) :
    IsUnit (1 - G).det ∧
      ∀ f : ι → ℂ, ∃ xstar : ι → ℂ,
        (xstar = G.mulVec xstar + f ∧
          ∀ y : ι → ℂ, y = G.mulVec y + f → y = xstar) ∧
        ∀ x₀ : ι → ℂ,
          Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀)
            atTop (𝓝 xstar) ∧
          ∀ k : ℕ, (fun x ↦ G.mulVec x + f)^[k] x₀ - xstar =
            (G ^ k).mulVec (x₀ - xstar) := by
  have hu : IsUnit (1 - G) := by
    have hr := spectrum.mem_resolventSet_of_spectralRadius_lt (a := G) (k := (1 : ℂ))
      (by simpa using h)
    simpa [resolventSet] using hr
  have hd := (Matrix.isUnit_iff_isUnit_det (1 - G)).mp hu
  refine ⟨hd, fun f ↦ ?_⟩
  let xstar := (1 - G)⁻¹.mulVec f
  have hlin : (1 - G).mulVec xstar = f := by
    simp only [xstar, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hd, Matrix.one_mulVec]
  have hx : xstar = G.mulVec xstar + f := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hlin
    exact (sub_eq_iff_eq_add.mp hlin).trans (add_comm _ _)
  refine ⟨xstar, ⟨hx, ?_⟩, fun x₀ ↦ ?_⟩
  · intro y hy
    apply (Matrix.mulVec_injective_iff_isUnit.mpr hu)
    rw [hlin, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add]
    exact hy.trans (add_comm _ _)
  · have hp := (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one G).mpr h
    have ht : Tendsto (fun k : ℕ ↦ (G ^ k).mulVec (x₀ - xstar)) atTop (𝓝 0) := by
      have hc : Continuous (fun A : Matrix ι ι ℂ ↦ A.mulVec (x₀ - xstar)) :=
        continuous_id.matrix_mulVec continuous_const
      simpa only [Function.comp_def, Matrix.zero_mulVec] using (hc.tendsto 0).comp hp
    have heq (k : ℕ) : (fun x ↦ G.mulVec x + f)^[k] x₀ =
        (G ^ k).mulVec (x₀ - xstar) + xstar :=
      sub_eq_iff_eq_add.mp (iteration_error G f xstar x₀ hx k)
    refine ⟨?_, iteration_error G f xstar x₀ hx⟩
    simpa only [heq, zero_add] using ht.add_const xstar

private theorem iteration_increment {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℂ) (f : ι → ℂ) (k : ℕ) :
    (fun x ↦ G.mulVec x + f)^[k + 1] 0 - (fun x ↦ G.mulVec x + f)^[k] 0 =
      (G ^ k).mulVec f := by
  simpa only [Function.iterate_succ_apply, Matrix.mulVec_zero, zero_add, sub_zero]
    using iteration_difference G f f 0 k

private theorem converse {ι : Type*} [Fintype ι]
    (G : Matrix ι ι ℂ)
    (h : ∀ (f x₀ : ι → ℂ), ∃ l : ι → ℂ,
      Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀) atTop (𝓝 l)) :
    spectralRadius ℂ G < 1 := by
  classical
  have hv (f : ι → ℂ) : Tendsto (fun k : ℕ ↦ (G ^ k).mulVec f) atTop (𝓝 0) := by
    obtain ⟨l, hl⟩ := h f 0
    have hs := (tendsto_add_atTop_iff_nat 1).mpr hl
    simpa only [iteration_increment, sub_self] using hs.sub hl
  apply (Matrix.tendsto_pow_atTop_nhds_zero_iff_spectralRadius_lt_one G).mp
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply,
    Pi.zero_apply, Matrix.zero_apply] using
    (tendsto_pi_nhds.mp (hv (Pi.single j 1)) i)

end MathlibExt.Analysis.StationaryIterationConvergence

namespace WantedExt.Analysis.StationaryIterationConvergenceWanted

open MathlibExt.Analysis.StationaryIterationConvergence

/-- **Convergence of stationary iterations.** Let $G$ be a finite square complex matrix.
If its spectral radius is less than one, then $I-G$ is invertible. For every vector $f$,
the map $x\mapsto Gx+f$ has a unique fixed point $x^*$. For every initial vector $x_0$,
its iterates converge to $x^*$, and $x_k-x^*=G^k(x_0-x^*)$ for every natural number $k$.
Conversely, if the iterates converge for every $f$ and $x_0$, the spectral radius is less than one.

For a splitting $A=M-N$ with $M$ invertible, the iteration converges for every right-hand side
and initial vector if and only if the spectral radius of $M^{-1}N$ is less than one.
For any submultiplicative complex matrix norm $p$, the spectral radius of $G$ is at most $p(G)$;
thus $p(G)<1$ for some such norm suffices. Limits use the usual finite-dimensional topology.
The matrix index set may be empty.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
§4.2.1, equation (4.30), Theorem 4.1 and Corollary 4.2.
<https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>

Source: J. W. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024,
Lecture 12, *Splitting Methods*, 12 November 2024, splitting criterion and operator-norm lemmas.
<https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>

Source: Chi-Kwong Li, *Math 408: Advanced Linear Algebra*, Chapter 5, “Norms on matrices”,
spectral-radius theorem (a), for all submultiplicative matrix norms.
<https://www.math.wm.edu/~ckli/Courses/408/408note-5.pdf> -/
public theorem stationary_iteration_convergence
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) :
    (spectralRadius ℂ G < 1 →
      IsUnit (1 - G).det ∧
      ∀ f : ι → ℂ, ∃ xstar : ι → ℂ,
        (xstar = G.mulVec xstar + f ∧
          ∀ y : ι → ℂ, y = G.mulVec y + f → y = xstar) ∧
        ∀ x₀ : ι → ℂ,
          Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀)
            atTop (𝓝 xstar) ∧
          ∀ k : ℕ, (fun x ↦ G.mulVec x + f)^[k] x₀ - xstar =
            (G ^ k).mulVec (x₀ - xstar)) ∧
    ((∀ (f x₀ : ι → ℂ), ∃ l : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀) atTop (𝓝 l)) →
      spectralRadius ℂ G < 1) ∧
    (∀ (A : Matrix ι ι ℂ) (s : Matrix.Splitting A),
      (∀ (b x₀ : ι → ℂ), ∃ l : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (s.step b)^[k] x₀) atTop (𝓝 l)) ↔
      spectralRadius ℂ s.iterationMatrix < 1) ∧
    (∀ p : AlgebraNorm ℂ (Matrix ι ι ℂ),
      spectralRadius ℂ G ≤ ENNReal.ofReal (p G)) ∧
    ((∃ p : AlgebraNorm ℂ (Matrix ι ι ℂ), p G < 1) → spectralRadius ℂ G < 1)
    := by
  refine ⟨forward G, converse G, ?_, algebra_norm_bound G, ?_⟩
  · intro A s
    constructor
    · intro hs
      apply converse s.iterationMatrix
      intro f x₀
      obtain ⟨l, hl⟩ := hs (s.left.mulVec f) x₀
      refine ⟨l, ?_⟩
      have heq : s.step (s.left.mulVec f) =
          (fun x ↦ s.iterationMatrix.mulVec x + f) := by
        funext x
        dsimp [Matrix.Splitting.step, Matrix.splittingStep, Matrix.Splitting.iterationMatrix]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ s.isUnit_left_det,
          Matrix.one_mulVec]
      simpa only [heq] using hl
    · intro h b x₀
      obtain ⟨xstar, _, ht⟩ := (forward s.iterationMatrix h).2 (s.left⁻¹.mulVec b)
      exact ⟨xstar, (ht x₀).1⟩
  · rintro ⟨p, hp⟩
    exact (algebra_norm_bound G p).trans_lt (ENNReal.ofReal_lt_one.mpr hp)

end WantedExt.Analysis.StationaryIterationConvergenceWanted

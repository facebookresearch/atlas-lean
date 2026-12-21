/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ProjectiveTorus.Weights
import Mathlib.Tactic

/-!
# Reconstructing a projective point from weights and coordinate phases
-/

public noncomputable section
open Set Function Convexity Complex Projectivization
open scoped LinearAlgebra.Projectivization
namespace Topology.ProjectiveTorus

variable {ι : Type*}

/-- **Phase of a complex number.** The unit complex number $e^{i\arg z}$ (equal to $1$ at
$z=0$). -/
@[expose]
def direction (z : ℂ) : Circle := Circle.exp z.arg

lemma polar (z : ℂ) : (‖z‖ : ℂ) * (direction z : ℂ) = z := norm_mul_exp_arg_mul_I z

lemma direction_read {z : ℂ} (h : z ≠ 0) : (direction z : ℂ) = z / (‖z‖ : ℂ) := by
  apply (eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))).mpr
  rw [mul_comm]; exact polar z

lemma continuousAt_direction {z : ℂ} (h : z ≠ 0) : ContinuousAt direction z := by
  exact AddCircle.homeomorphCircle'.continuous.continuousAt.comp
    (Complex.continuousAt_arg_coe_angle h)

/-- **Amplitude of a weight.** The real square root $\sqrt{t_i}$, as a complex number. -/
@[expose]
def amplitude (t : StdSimplex ℝ ι) (i : ι) : ℂ := Real.sqrt (t.weights i)

lemma amplitude_ne {t : StdSimplex ℝ ι} {i : ι} : amplitude t i ≠ 0 ↔ 0 < t.weights i := by
  simp [amplitude,lt_iff_le_and_ne,(t.weights_nonneg i),ne_comm]

lemma amp_mass [Fintype ι] (t : StdSimplex ℝ ι) : mass (amplitude t) = 1 := by
  simp [mass,amplitude,Real.sq_sqrt]

lemma amp_nonzero [Finite ι] (t : StdSimplex ℝ ι) : amplitude t ≠ 0 := by
  let _ := Fintype.ofFinite ι
  intro e; have k := amp_mass t; rw [e] at k; simp [mass] at k

lemma act_coord (g : ι → Circle) (v : ι → ℂ) (i : ι) : (g • v) i = (g i : ℂ)*v i := rfl

lemma act_mass [Fintype ι] (g : ι → Circle) (v : ι → ℂ) : mass (g • v) = mass v := by
  simp [mass]

variable [Fintype ι]

/-- **Assembly from weights and phases.** The projective point $[g_i\sqrt{t_i}]_i$. -/
@[expose]
def assemble (t : StdSimplex ℝ ι) (g : ι → Circle) : ℙ ℂ (ι → ℂ) :=
  mk ℂ (g • amplitude t) ((smul_ne_zero_iff_ne g).mpr (amp_nonzero t))

lemma continuous_assemble :
    Continuous (fun p : StdSimplex ℝ ι × (ι → Circle) => assemble p.1 p.2) := by
  apply Projectivization.continuous_mk _; apply continuous_pi; intro i
  change Continuous fun p : StdSimplex ℝ ι × (ι → Circle) =>
    (p.2 i : ℂ) * (Real.sqrt (p.1.weights i) : ℂ)
  exact (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).mul
    (continuous_ofReal.comp (Real.continuous_sqrt.comp
      ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst)))

/-- **Taking nonnegative square roots gives a continuous section of the projective orbit map.**
On the real standard simplex, take the complex projective class of the nonnegative real square
roots of all the weights. This section is continuous even at the boundary; assigning arbitrary
unit phases to those roots does not change the resulting normalized squared weights.

Source: Derived here for the orbit-space identification posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.8x, printed p. 158.
-/
theorem section_read : Continuous (fun t : StdSimplex ℝ ι => assemble t 1) ∧
    ∀ (t : StdSimplex ℝ ι) g, weights (assemble t g) = t := by
  refine ⟨continuous_assemble.comp (continuous_id.prodMk continuous_const),?_⟩
  intro t g; apply StdSimplex.ext; ext i
  rw [assemble,weights_mk,act_mass,amp_mass,div_one,act_coord,norm_mul,Circle.norm_coe,one_mul]
  simp [amplitude,Real.sq_sqrt]

lemma rebuild (v : ι → ℂ) (hv : v ≠ 0) :
    assemble (weights (mk ℂ v hv)) (fun i => direction (v i)) = mk ℂ v hv := by
  apply (mk_eq_mk_iff' ℂ ..).mpr
  use ((Real.sqrt (mass v) : ℂ)⁻¹); funext i
  rw [Pi.smul_apply,smul_eq_mul,act_coord,amplitude,weights_mk,Real.sqrt_div (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _),Complex.ofReal_div,div_eq_mul_inv]
  linear_combination ((Real.sqrt (mass v) : ℂ)⁻¹) * (polar (v i)).symm

end Topology.ProjectiveTorus

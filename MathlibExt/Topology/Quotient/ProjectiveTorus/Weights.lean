/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import MathlibExt.Topology.Algebra.Projectivization
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic

/-!
# Normalized squared coordinate norms in complex projective space
-/

public noncomputable section
open Set Function Convexity Projectivization
open scoped LinearAlgebra.Projectivization
namespace Topology.ProjectiveTorus

variable {ι : Type*} [Fintype ι]

/-- **Squared norm.** The sum $\sum_i|v_i|^2$. -/
@[expose]
def mass (v : ι → ℂ) : ℝ := ∑ i, ‖v i‖^2

lemma mass_pos {v : ι → ℂ} (h : v ≠ 0) : 0 < mass v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero
    (norm_ne_zero_iff.mpr hi)⟩

lemma mass_scale (c : ℂ) (v : ι → ℂ) : mass (c • v) = ‖c‖^2 * mass v := by
  simp [mass,Pi.smul_apply,smul_eq_mul,mul_pow,Finset.mul_sum]

private def figures (v : {v : ι → ℂ // v ≠ 0}) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm fun i => ‖v.val i‖^2 / mass v.val
  nonneg i := div_nonneg (sq_nonneg _) (mass_pos v.property).le
  total := by
    suffices h : (∑ i, ‖v.val i‖^2) / mass v.val = 1 by
      simpa [Finsupp.sum_fintype, ← Finset.sum_div] using h
    exact div_self (mass_pos v.property).ne'

/-- **Weight map.** The point $[v]$ of projective space goes to the point of the standard
simplex with coordinates $|v_i|^2/\sum_j|v_j|^2$; this does not depend on the representative
$v$. -/
def weights : ℙ ℂ (ι → ℂ) → StdSimplex ℝ ι := Projectivization.lift figures (by
  intro a b c e; have hc : c ≠ 0 := by intro h; apply a.property; rw [e,h,zero_smul]
  apply StdSimplex.ext; ext i; change ‖a.val i‖^2 / mass a.val = ‖b.val i‖^2 / mass b.val
  rw [e,mass_scale,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  exact mul_div_mul_left _ _ (by positivity))

lemma weights_mk (v : ι → ℂ) (hv : v ≠ 0) (i : ι) :
    (weights (mk ℂ v hv)).weights i = ‖v i‖^2 / mass v := by rfl

lemma continuous_weights : Continuous (weights (ι := ι)) := by
  apply Projectivization.continuous_iff.mpr
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff.mpr
  apply continuous_pi; intro i
  change Continuous (fun p : {v : ι → ℂ // v ≠ 0} => ‖p.val i‖^2 / mass p.val)
  apply Continuous.div₀ _ _ (fun p => (mass_pos p.property).ne')
  · exact ((continuous_apply i).comp continuous_subtype_val).norm.pow 2
  · exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).norm.pow 2

/-- **Positive simplex coordinates record exactly the nonzero homogeneous coordinates.**
For a complex projective point with a nonzero finite coordinate vector, normalizing the squared
coordinate norms by their sum gives a point of the real standard simplex. A coordinate has
positive weight precisely when the corresponding homogeneous coordinate does not vanish.

Source: Derived here for the orbit-space identification posed as an exercise in O. Viro,
O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.8x, printed p. 158.
-/
theorem support_read (v : ι → ℂ) (hv : v ≠ 0) (i : ι) :
    0 < (weights (mk ℂ v hv)).weights i ↔ v i ≠ 0 := by
  rw [weights_mk,div_pos_iff_of_pos_right (mass_pos hv),sq_pos_iff,norm_ne_zero_iff]

end Topology.ProjectiveTorus

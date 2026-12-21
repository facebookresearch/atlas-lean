/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.ProjectiveTorus.Isotropy
import Mathlib.Tactic

/-!
# Reading phases relative to a marked homogeneous coordinate
-/

public noncomputable section
open Set Function Convexity Complex Projectivization
open scoped LinearAlgebra.Projectivization
namespace Topology.ProjectiveTorus

variable {ι : Type*}

/-- **Relative phase.** The phase of $z_j/z_i$ at the projective point $p=[z]$, computed with
Mathlib's `Projectivization` ratio of the two coordinate maps. -/
@[expose]
def relative (i j : ι) (p : ℙ ℂ (ι → ℂ)) : Circle :=
  direction (ratio (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i)
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) j) p)

lemma relative_mk (i j : ι) (v : ι → ℂ) (hv : v ≠ 0) :
    relative i j (mk ℂ v hv) = direction (v j / v i) := by simp [relative]

private lemma unit_scale (u : Circle) {x : ℝ} (hp : 0 < x) : direction ((u : ℂ)*x) = u := by
  apply Subtype.ext; rw [direction_read (mul_ne_zero u.coe_ne_zero (ofReal_ne_zero.mpr hp.ne'))]
  rw [norm_mul,Circle.norm_coe,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  exact mul_div_cancel_right₀ _ (ofReal_ne_zero.mpr hp.ne')

variable [Fintype ι]

lemma relative_continuousAt (i j : ι) (p : ℙ ℂ (ι → ℂ))
    (hi : 0 < (weights p).weights i) (hj : 0 < (weights p).weights j) :
    ContinuousAt (relative i j) p := by
  induction p using Projectivization.ind with | h v hv =>
    let e := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ)
    have ni := (support_read v hv i).mp hi; have nj := (support_read v hv j).mp hj
    have mem : mk ℂ v hv ∈ affineOpen (e i) := (mk_mem_affineOpen ..).mpr ni
    have val : ratio (e i) (e j) (mk ℂ v hv) ≠ 0 := by rw [ratio_mk]; exact div_ne_zero nj ni
    exact (continuousAt_direction val).comp ((continuousOn_ratio (e i) (e j)).continuousAt
      ((isOpen_affineOpen (e i)).mem_nhds mem))

/-- **Relative phases are read from coordinate ratios on every fixed-support orbit.**
Given simplex weights and unit phases, suppose coordinates $i$ and $j$ both have positive
weight. The unit phase of the homogeneous ratio $z_j/z_i$ of the reconstructed point equals
$g_j/g_i$. No assertion of continuity of this phase at a vanishing coordinate is made.

Source: Derived here for the torus orbits posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.8x, printed p. 158.
-/
theorem relative_read (t : StdSimplex ℝ ι) (g : ι → Circle) {i j : ι}
    (hi : 0 < t.weights i) (hj : 0 < t.weights j) : relative i j (assemble t g) = g j / g i := by
  rw [assemble,relative_mk,act_coord,act_coord]
  rw [mul_div_mul_comm,amplitude,amplitude,← Complex.ofReal_div,← Circle.coe_div]
  exact unit_scale _ (div_pos (Real.sqrt_pos.mpr hj) (Real.sqrt_pos.mpr hi))

lemma change_anchor (p : ℙ ℂ (ι → ℂ)) {i j k : ι} (hi : 0 < (weights p).weights i)
    (hj : 0 < (weights p).weights j) (hk : 0 < (weights p).weights k) :
    relative i j p * relative j k p = relative i k p := by
  obtain ⟨g,e⟩ := representation p
  conv_lhs => rw [← e,relative_read _ _ hi hj,relative_read _ _ hj hk]
  conv_rhs => rw [← e,relative_read _ _ hi hk]
  simp [div_eq_mul_inv,mul_left_comm]

end Topology.ProjectiveTorus

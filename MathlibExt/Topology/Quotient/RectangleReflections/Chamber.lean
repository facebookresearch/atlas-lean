/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.RectangleReflections.Phases
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic

/-!
# Returning the full orbit to its unique point of the original closed rectangle
-/

public noncomputable section
open Set Complex Function Topology
namespace Topology.RectangleReflections

/-- The closed rectangle $[0,a]\times[0,b]$. -/
@[expose]
def chamber (a b : ℝ) := Icc 0 a ×ˢ Icc 0 b

private def unfoldAngle (a t : ℝ) := a * (Real.arccos t / Real.pi)

private lemma angle_range {a : ℝ} (ha : 0 < a) (t : ℝ) : unfoldAngle a t ∈ Icc 0 a := by
  have hp := Real.pi_pos; have l := Real.arccos_nonneg t; have u := Real.arccos_le_pi t
  exact ⟨mul_nonneg ha.le (div_nonneg l hp.le),mul_le_of_le_one_right ha.le ((div_le_one hp).mpr u)⟩

private lemma real_phase (a x : ℝ) : (phase a x).val.re = Real.cos (Real.pi/a*x) := by
  simp [phase,Circle.coe_exp,Complex.exp_re]

private lemma phase_unfold {a t : ℝ} (ha : 0 < a) (ht : |t| ≤ 1) :
    (phase a (unfoldAngle a t)).val.re = t := by
  rw [real_phase]; have eq : Real.pi/a * unfoldAngle a t = Real.arccos t := by
    unfold unfoldAngle; field_simp
  rw [eq]; exact Real.cos_arccos (abs_le.mp ht).1 (abs_le.mp ht).2

private lemma unfold_phase {a x : ℝ} (ha : 0 < a) (hx : x ∈ Icc 0 a) :
    unfoldAngle a (phase a x).val.re = x := by
  rw [real_phase,unfoldAngle,Real.arccos_cos]; · field_simp
  · exact mul_nonneg (div_nonneg Real.pi_pos.le ha.le) hx.1
  · rw [div_mul_eq_mul_div,div_le_iff₀ ha]; gcongr; exact hx.2

lemma continuous_basepoint : Continuous basepoint := by
  unfold basepoint; apply Continuous.subtype_mk
  exact continuous_fst.comp (continuous_subtype_val.comp marks_continuous)

lemma base_quotient : IsQuotientMap basepoint := by
  apply IsQuotientMap.of_surjective_continuous _ continuous_basepoint
  intro u; obtain ⟨hx,hy⟩ := (board_iff _).mp u.property
  exact ⟨(upper _ hx,upper _ hy),Subtype.ext rfl⟩

/-- **The two phase real parts give coordinates on the original fundamental rectangle.**
For side lengths $a,b>0$, the map $(x,y)\mapsto(\cos(\pi x/a),\cos(\pi y/b))$ restricts to
a homeomorphism from $[0,a]\times[0,b]$ to the closed square $[-1,1]^2$. Its two inverse
coordinates are the principal arccosines scaled by the corresponding side length divided by π.

Source: Derived here for the rectangle orbit space posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov, [*Elementary Topology: Problem
Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf), the
authors' undated copy (the copy prints no edition or year), §29, Problem 29.6x, printed p. 158. -/
def chamber_chart {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : chamber a b ≃ₜ board where
  toFun p := basepoint (torus a b p.val)
  invFun u := ⟨(unfoldAngle a u.val.1,unfoldAngle b u.val.2),⟨angle_range ha _,angle_range hb _⟩⟩
  left_inv p := Subtype.ext (Prod.ext (unfold_phase ha p.property.1) (unfold_phase hb p.property.2))
  right_inv u := Subtype.ext (Prod.ext (phase_unfold ha ((board_iff _).mp u.property).1)
    (phase_unfold hb ((board_iff _).mp u.property).2))
  continuous_toFun := continuous_basepoint.comp ((torus_open ha hb).continuous.comp
    continuous_subtype_val)
  continuous_invFun := by apply Continuous.subtype_mk; unfold unfoldAngle; fun_prop

lemma chamber_read {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (p : chamber a b) :
    chamber_chart ha hb p = basepoint (torus a b p.val) := by rfl

end Topology.RectangleReflections

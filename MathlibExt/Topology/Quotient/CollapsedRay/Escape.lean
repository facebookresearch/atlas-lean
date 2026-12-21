/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.CollapsedRay.Bijection
import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic

/-!
# Escape to the extra disk point without convergence in the quotient
-/

public noncomputable section
open Set Filter Metric Complex Function Topology
namespace Topology.CollapsedPlaneRay

private def scale (p : half) : ℂ := I + (⟨p.val.re, p.val.im⁻¹⟩ : ℂ)

lemma comparison_difference (p : half) (h : 0 < p.val.im) :
    (comparison (point p)).val - I = 2 / (I + (⟨p.val.re,p.val.im⁻¹⟩ : ℂ)) := by
  rw [comparison_read,value_inside p h,interior_read]; dsimp only
  let w : ℂ := ⟨p.val.re, p.val.im⁻¹⟩
  have ne : I + w ≠ 0 := by
    intro eq; have im := congrArg Complex.im eq; simp [w] at im; linarith [inv_pos.mpr h]
  change -I * ((I-w)/(I+w)) - I = 2/(I+w)
  rw [← mul_div_assoc,div_sub' ne]; congr 1; ring_nf; simp

lemma escape_images {α : Type*} {l : Filter α} (p : α → half) (hi : ∀ a, 0 < (p a).val.im)
    (esc : Tendsto (fun a => |(p a).val.re|) l atTop) :
    Tendsto (fun a => comparison (point (p a))) l (𝓝 (comparison tip)) := by
  have grow : Tendsto (fun a => ‖scale (p a)‖) l atTop := tendsto_atTop_mono (fun a => by
    simpa [scale] using abs_re_le_norm (scale (p a))) esc
  have inv : Tendsto (fun a => (scale (p a))⁻¹) l (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp grow)
  rw [tendsto_subtype_rng, comparison_tip]; apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have h := (tendsto_const_nhds (x := (2:ℂ))).mul inv
  simpa only [comparison_difference _ (hi _), div_eq_mul_inv, scale, mul_zero, norm_zero]
    using h.norm

/-- **Horizontal escape at unit height separates the comparison topology from the quotient.**
For the half-plane representatives $n+i$, the images of their squared classes under the
comparison tend to the added boundary point of the disk, while the classes themselves do not
converge to the collapsed ray.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §22, Problem 22.7, printed p. 120,
which asks whether the spaces are homeomorphic. -/
theorem escaping_row :
    let p (n : ℕ) : half := ⟨⟨n,1⟩,zero_le_one⟩
    Tendsto (fun n => comparison (point (p n))) atTop (𝓝 (comparison tip)) ∧
      ¬ Tendsto (point ∘ p) atTop (𝓝 tip) := by
  intro p
  refine ⟨escape_images p (fun _ => zero_lt_one) ?_,?_⟩
  · simpa [p] using tendsto_natCast_atTop_atTop (R := ℝ)
  intro h; obtain ⟨R,k⟩ := ((sequence_iff p (fun _ => zero_lt_one)).mp h).2
  obtain ⟨n,hn⟩ := exists_nat_gt R; exact hn.not_ge (by simpa [p] using k n)

end Topology.CollapsedPlaneRay

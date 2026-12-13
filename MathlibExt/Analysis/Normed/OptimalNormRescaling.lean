/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Optimal scalar calibration of two equivalent norms

For a continuous linear isomorphism between nonzero real normed spaces, let $m$ and $M$ be the
infimum and supremum of unit-vector stretches. The unique scale minimizing uniform relative error
is $2/(M+m)$, whether or not either bound is attained. In finite dimensions both are attained.
-/

public section

open Set Metric

namespace OptimalNormRescaling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Nontrivial E]

local notation "upper" => (fun e : E ≃L[ℝ] F => ‖(e : E →L[ℝ] F)‖)
local notation "lower" => (fun e : E ≃L[ℝ] F => ‖(ContinuousLinearEquiv.symm e : F →L[ℝ] E)‖⁻¹)

private theorem bounds (e : E ≃L[ℝ] F) (x : E) :
    lower e * ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ upper e * ‖x‖ := by
  refine ⟨(inv_mul_le_iff₀ e.norm_symm_pos).mpr ?_, e.toContinuousLinearMap.le_opNorm x⟩
  simpa using e.symm.toContinuousLinearMap.le_opNorm (e x)

private theorem norming [FiniteDimensional ℝ E] (T : E →L[ℝ] F) :
    ∃ x : E, ‖x‖ = 1 ∧ ‖T x‖ = ‖T‖ := by
  have hK := (isCompact_sphere (0 : E) 1).image T.continuous.norm
  have hn : (sphere (0 : E) 1).Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨x, hx, he⟩ := hK.sSup_mem (hn.image _)
  exact ⟨x, mem_sphere_zero_iff_norm.mp hx, he.trans T.sSup_sphere_eq_norm⟩

/-- **The optimal lower and upper stretch factors are attained in finite dimensions.**
For a continuous linear isomorphism $T:E\to F$ from a nonzero finite-dimensional real normed
space, the set of values $\|Tx\|$ for unit vectors $x$ has minimum $1/\|T^{-1}\|$ and maximum
$\|T\|$, where both operator norms use the given norms on the two spaces.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.13(a–b), p. 33, asks for positive comparison constants for basis coordinates and for two
norms. The hint refers to the unit sphere in Exercise 8.2.12. The sharp, attained constants
for an isomorphism are derived here. -/
theorem attained_stretches [FiniteDimensional ℝ E] (e : E ≃L[ℝ] F) :
    let S := (fun x => ‖e x‖) '' sphere (0 : E) 1
    IsLeast S (lower e) ∧ IsGreatest S (upper e) := by
  let _ : Nontrivial F := e.symm.toEquiv.nontrivial
  let _ : FiniteDimensional ℝ F := e.toLinearEquiv.finiteDimensional
  obtain ⟨x, hx, hM⟩ := norming e.toContinuousLinearMap
  obtain ⟨y, hy, hm⟩ := norming e.symm.toContinuousLinearMap
  change ‖e.symm y‖ = ‖e.symm.toContinuousLinearMap‖ at hm
  refine ⟨⟨⟨lower e • e.symm y, mem_sphere_zero_iff_norm.mpr ?_, ?_⟩, ?_⟩,
    ⟨⟨x, mem_sphere_zero_iff_norm.mpr hx, hM⟩, ?_⟩⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), hm]
    exact inv_mul_cancel₀ e.norm_symm_pos.ne'
  · simp [norm_smul, hy]
  · rintro _ ⟨z, hz, rfl⟩; simpa [mem_sphere_zero_iff_norm.mp hz] using (bounds e z).1
  · rintro _ ⟨z, hz, rfl⟩; simpa [mem_sphere_zero_iff_norm.mp hz] using (bounds e z).2

/-- **Two endpoint inequalities test a uniform relative norm error.**
Let $T:E\to F$ be a continuous linear isomorphism of nonzero real normed spaces, with
$m=1/\|T^{-1}\|$ and $M=\|T\|$. For $a>0$ and real $d$, the estimate
$|a\|Tx\|-\|x\||\le d\|x\|$ holds for every $x$ if and only if $1-d\le am$ and $aM\le1+d$.
Neither finite dimension nor attainment of the extreme stretches is assumed.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.13(a–c), p. 33, concerns equivalence of finite-dimensional norms and their topologies.
The sharp error test for a rescaled norm is derived here. -/
theorem relative_error_iff (e : E ≃L[ℝ] F) {a d : ℝ} (ha : 0 < a) :
    (∀ x : E, |a * ‖e x‖ - ‖x‖| ≤ d * ‖x‖) ↔ 1 - d ≤ a * lower e ∧ a * upper e ≤ 1 + d := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : E))).mpr zero_le_one
    have hd : 0 ≤ d := by
      have H := (abs_nonneg _).trans (h x); simpa [mem_sphere_zero_iff_norm.mp hx] using H
    constructor
    · by_cases hl : 0 < 1 - d
      · have hI : ‖e.symm.toContinuousLinearMap‖ ≤ a / (1 - d) := by
          apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg ha.le hl.le)
          intro y; rw [div_mul_eq_mul_div, le_div_iff₀ hl]
          change ‖e.symm y‖ * (1 - d) ≤ a * ‖y‖
          have H := (abs_le.mp (h (e.symm y))).1; rw [e.apply_symm_apply] at H; linarith
        have H := (le_div_iff₀ hl).mp hI
        rw [← div_eq_mul_inv, le_div_iff₀ e.norm_symm_pos]; linarith
      · exact (le_of_not_gt hl).trans (mul_nonneg ha.le (inv_nonneg.mpr (norm_nonneg _)))
    · have hM : upper e ≤ (1 + d) / a := by
        apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
        intro y; rw [div_mul_eq_mul_div, le_div_iff₀ ha]
        change ‖e y‖ * a ≤ (1 + d) * ‖y‖
        linarith only [(abs_le.mp (h y)).2]
      linarith only [(le_div_iff₀ ha).mp hM]
  · rintro ⟨hl, hu⟩ x; obtain ⟨hm, hM⟩ := bounds e x
    rw [abs_le]; constructor
    · linarith only [mul_le_mul_of_nonneg_right hl (norm_nonneg x),
        mul_le_mul_of_nonneg_left hm ha.le]
    · linarith only [mul_le_mul_of_nonneg_right hu (norm_nonneg x),
        mul_le_mul_of_nonneg_left hM ha.le]

/-- **Unique rescaling that minimizes the worst relative error between equivalent norms.**
Let $T$ be a continuous linear isomorphism of nonzero real normed spaces, $m=1/\|T^{-1}\|$
and $M=\|T\|$. The least $d$ such that some $a>0$ satisfies
$|a\|Tx\|-\|x\||\le d\|x\|$ for all $x$ is $(M-m)/(M+m)$. At this optimal error a positive
scale works if and only if it equals $2/(M+m)$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §8.2, Exercise
8.2.13, p. 33, asks for existence of norm-equivalence bounds. The minimax error and its
unique optimal scale, also valid for infinite-dimensional isomorphisms, are derived here. -/
theorem minimax_rescaling (e : E ≃L[ℝ] F) :
    let M := upper e
    let m := lower e
    let d := (M - m) / (M + m)
    IsLeast {δ : ℝ | ∃ a > 0, ∀ x : E, |a * ‖e x‖ - ‖x‖| ≤ δ * ‖x‖} d ∧
      ∀ a > 0, (∀ x : E, |a * ‖e x‖ - ‖x‖| ≤ d * ‖x‖) ↔ a = 2 / (M + m) := by
  intro M m d
  have hM : 0 < M := e.norm_pos
  have hm : 0 < m := inv_pos.mpr e.norm_symm_pos
  have hp : 0 < M + m := add_pos hM hm
  let c := 2 / (M + m)
  have hc : 0 < c := div_pos (by norm_num) hp
  have h₁ : 1 - d = c * m := by dsimp only [c, d]; field_simp; ring
  have h₂ : 1 + d = c * M := by dsimp only [c, d]; field_simp; ring
  have opt {a : ℝ} (ha : 0 < a) :
      (∀ x : E, |a * ‖e x‖ - ‖x‖| ≤ d * ‖x‖) ↔ a = c := by
    rw [relative_error_iff e ha]; change (1 - d ≤ a * m ∧ a * M ≤ 1 + d) ↔ a = c
    rw [h₁, h₂, mul_le_mul_iff_left₀ hm, mul_le_mul_iff_left₀ hM]; exact le_antisymm_iff.symm.trans
      ⟨fun h => h.symm, fun h => h.symm⟩
  refine ⟨⟨⟨c, hc, (opt hc).mpr rfl⟩, ?_⟩, fun a ha => opt ha⟩
  rintro δ ⟨a, ha, he⟩
  obtain ⟨hl, hu⟩ := (relative_error_iff e ha).mp he
  change 1 - δ ≤ a * m at hl; change a * M ≤ 1 + δ at hu
  apply (div_le_iff₀ hp).mpr
  linarith only [mul_le_mul_of_nonneg_right hl hM.le, mul_le_mul_of_nonneg_right hu hm.le]

end OptimalNormRescaling

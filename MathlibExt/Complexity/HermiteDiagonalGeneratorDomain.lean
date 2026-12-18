/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.Complexity
open Real Filter Set
open scoped Topology

private lemma quotientLimit (d : ℝ) : Tendsto (fun t => (1-exp (-t*d))/t) (𝓝[>] 0) (𝓝 d) := by
  have h : HasDerivAt (fun t : ℝ => 1-exp (-t*d)) d 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).neg.mul_const d).exp.const_sub 1)
  have l := h.tendsto_slope.mono_left (nhdsWithin_mono _ (show Ioi (0:ℝ) ⊆ {0}ᶜ from
    fun _ h => ne_of_gt h))
  apply l.congr; intro t; simp [slope_def_field]

/-- **Degree-weighted square summability characterizes the diagonal noise generator.**
Let $a_i$ be real coefficients with summable squares and $d_i$ natural-number degrees.
Damp each coefficient by $e^{-td_i}$ for $t>0$. The difference from its original value,
divided by $t$, converges in square-sum norm exactly when $(d_i a_i)$ is square summable;
it then converges to that family alone. For every $s>0$ the damped family
$(e^{-sd_i}a_i)$ meets this criterion: $(d_i e^{-sd_i}a_i)$ is square summable. This statement
is in coefficient space, not physical Gaussian space.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 11.18(a,c), p. 373, which asks about the Gaussian noise
generator domain and smoothing. The coefficient-space equivalence and uniqueness of the
derivative are proved here for any natural-number degree grading, not an identification of
actual Gaussian functions with their Hermite expansions. The differential representation in part
(b) is not claimed. Part (c) is covered only for $\rho=e^{-s}\in(0,1)$, not for all
$\rho\in(-1,1)$. -/
theorem hermite_diagonal_generator_domain {I : Type*} (d : I → ℕ) (a : I → ℝ)
    (ha : Summable (fun i => (a i) ^ 2)) :
    let D := fun i => (d i:ℝ)*a i
    let Q := fun (t : ℝ) i => ((1-exp (-t*d i))/t)*a i
    let strong := fun g : I → ℝ => Summable (fun i => (g i)^2) ∧
      (∀ t>0, Summable (fun i => (Q t i-g i)^2)) ∧
      Tendsto (fun t => ∑' i,(Q t i-g i)^2) (𝓝[>] 0) (𝓝 0)
    (∀ g, strong g ↔ Summable (fun i => (D i)^2) ∧ g=D) ∧
      ∀ s>0, Summable (fun i => ((d i:ℝ)*(exp (-s*d i)*a i))^2) := by
  intro D Q strong
  have each i : Tendsto (fun t => Q t i) (𝓝[>] 0) (𝓝 (D i)) := (quotientLimit (d i)).mul_const _
  have tpos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have bound {t : ℝ} (ht : 0<t) i : (Q t i-D i)^2 ≤ (D i)^2 := by
    let m := (d i:ℝ); let b := (1-exp (-t*m))/t
    have m0 : 0≤m := Nat.cast_nonneg _
    have b0 : 0≤b := div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by nlinarith))) ht.le
    have bm : b≤m := (div_le_iff₀ ht).mpr (by linarith only [add_one_le_exp (-t*m)])
    have e : (Q t i-D i)^2=(b-m)^2*(a i)^2 := by dsimp [Q,D,b,m]; ring
    rw [e]; dsimp only [D]; rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [mul_nonneg b0 (sub_nonneg.mpr bm),mul_nonneg m0 b0]
  constructor
  · intro g; constructor
    · rintro ⟨hg,sum,lim⟩
      have geq : g=D := by
        funext i
        have small : Tendsto (fun t => (Q t i-g i)^2) (𝓝[>] 0) (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
            (Eventually.of_forall fun _ => sq_nonneg _)
            (tpos.mono fun t ht => (sum t ht).le_tsum i (fun _ _ => sq_nonneg _))
        have val := tendsto_nhds_unique (((each i).sub_const (g i)).pow 2) small
        nlinarith only [val]
      exact ⟨geq ▸ hg,geq⟩
    · rintro ⟨hs,rfl⟩
      refine ⟨hs,fun t ht => hs.of_nonneg_of_le (fun _ => sq_nonneg _) (bound ht),?_⟩
      have lim := tendsto_tsum_of_dominated_convergence (f := fun t i => (Q t i-D i)^2)
        (g := fun _ => (0:ℝ)) hs (fun i => by simpa using ((each i).sub_const (D i)).pow 2)
        (tpos.mono fun t ht i => by
          rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact bound ht i)
      simpa using lim
  · intro s hs
    have major := ha.mul_left ((1/s)^2)
    apply major.of_nonneg_of_le (fun _ => sq_nonneg _); intro i
    have m0 : 0≤(d i:ℝ) := Nat.cast_nonneg _
    have h : (d i:ℝ)*exp (-s*d i) ≤ 1/s := by
      rw [neg_mul,exp_neg,← div_eq_mul_inv]; apply (div_le_div_iff₀ (exp_pos _) hs).mpr
      linarith only [add_one_le_exp (s*d i)]
    rw [← mul_assoc,mul_pow]; exact mul_le_mul_of_nonneg_right
      ((sq_le_sq₀ (by positivity) (by positivity)).mpr h) (sq_nonneg _)

end MathlibExt.Complexity

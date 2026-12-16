/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import MathlibExt.Combinatorics.Enumerative.Partition.EulerQuotientInversePsiThreeDissection
import Mathlib.NumberTheory.ModularForms.QExpansion
import MathlibExt.NumberTheory.ModularForms.JacobiTheta.RamanujanPsiFChi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Three-dissection of the Euler quotient $f_2 / (f_1 f_4)$

The denominator-cleared three-dissection of the integer Euler products follows by applying
`eulerFunction_one_div_two_sq_eq` at the negated argument. Near zero the Euler factors are
nonzero. The public `qExpansion` operations transfer this analytic identity to power series.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7 (arXiv:2308.09999),
Lemma 7 (`jis-2024-24.4.7-lem-7`).
-/

open PowerSeries Filter Topology UpperHalfPlane
open scoped PowerSeries.WithPiTopology

namespace MetaMathlibExt

@[expose] public section

private theorem cusp_pullback (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    cuspFunction 1 (fun τ : ℍ => f (Function.Periodic.qParam 1 τ)) =ᶠ[𝓝 0] f := by
  let g : ℍ → ℂ := fun τ => f (Function.Periodic.qParam 1 τ)
  have hn (z : ℂ) (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
      (g ∘ ofComplex ∘ Function.Periodic.invQParam 1) z = f z := by
    dsimp only [g, Function.comp_apply]
    rw [ofComplex_apply_of_im_pos
      (Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hz1 hz)]
    rw [Function.Periodic.qParam_right_inv one_ne_zero hz]
  have ht : Tendsto (g ∘ ofComplex ∘ Function.Periodic.invQParam 1) (𝓝[≠] 0) (𝓝 (f 0)) := by
    apply (hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with z hz hz1
    exact (hn z hz (by simpa [Metric.mem_ball, dist_zero_right] using hz1)).symm
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) one_pos] with z hz1
  by_cases hz : z = 0
  · subst z
    simpa only [cuspFunction, Function.Periodic.cuspFunction, Function.update_self,
      Function.comp_assoc] using ht.limUnder_eq
  · rw [cuspFunction, Function.Periodic.cuspFunction_eq_of_ne_zero 1 _ hz]
    exact hn z hz (by simpa [Metric.mem_ball, dist_zero_right] using hz1)

private def analyticCusp : Subring (ℍ → ℂ) where
  carrier := {f | AnalyticAt ℂ (cuspFunction 1 f) 0}
  zero_mem' := by
    change AnalyticAt ℂ (cuspFunction 1 (0 : ℍ → ℂ)) 0
    simp only [cuspFunction, Pi.zero_comp, Function.Periodic.cuspFunction_zero]
    exact analyticAt_const
  one_mem' := by
    change AnalyticAt ℂ (cuspFunction 1 (1 : ℍ → ℂ)) 0
    have hc : cuspFunction 1 (1 : ℍ → ℂ) = (1 : ℂ → ℂ) := by
      simp only [cuspFunction, Function.Periodic.cuspFunction, Function.comp_def,
        Pi.one_apply, tendsto_const_nhds.limUnder_eq]
      ext z
      simp
    rw [hc]
    exact analyticAt_const
  add_mem' := by
    intro f g hf hg
    change AnalyticAt ℂ (cuspFunction 1 (f + g)) 0
    rw [cuspFunction_add hf.continuousAt hg.continuousAt]
    exact hf.add hg
  neg_mem' := by
    intro f hf
    change AnalyticAt ℂ (cuspFunction 1 (-f)) 0
    rw [cuspFunction_neg hf.continuousAt]
    exact hf.neg
  mul_mem' := by
    intro f g hf hg
    change AnalyticAt ℂ (cuspFunction 1 (f * g)) 0
    rw [cuspFunction_mul hf.continuousAt hg.continuousAt]
    exact hf.mul hg

private noncomputable def expansion : analyticCusp →+* ℂ⟦X⟧ where
  toFun f := qExpansion 1 f.val
  map_one' := qExpansion_one 1
  map_zero' := qExpansion_zero 1
  map_add' f g := qExpansion_add f.property g.property
  map_mul' f g := qExpansion_mul f.property g.property

private noncomputable def pullback (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) : analyticCusp :=
  ⟨fun τ => f (Function.Periodic.qParam 1 τ),
    hf.congr (cusp_pullback f hf).symm⟩

private theorem expansion_pullback (f : ℂ → ℂ) (F : ℤ⟦X⟧)
    (hF : HasFPowerSeriesOnBall f
      (.ofScalars ℂ (fun n => (F.coeff n : ℂ))) 0 1) :
    expansion (pullback f hF.analyticAt) = map (Int.castRingHom ℂ) F := by
  have hp := hF.hasFPowerSeriesAt.congr (cusp_pullback f hF.analyticAt).symm
  have he := hp.eq_formalMultilinearSeries hp.analyticAt.hasFPowerSeriesAt
  ext n
  have hn := congrArg (fun s : FormalMultilinearSeries ℂ ℂ ℂ => s.coeff n) he
  simpa [expansion, pullback, qExpansion_coeff, FormalMultilinearSeries.coeff_ofScalars,
    coeff_map, smul_eq_mul, div_eq_mul_inv, mul_comm] using hn.symm

private theorem euler_powerSeries (k : ℕ) (hk : k ≠ 0) :
    HasFPowerSeriesOnBall (fun q : ℂ => eulerFunction (q ^ k))
      (.ofScalars ℂ (fun n => ((qEulerProduct k).coeff n : ℂ))) 0 1 := by
  constructor
  · apply (FormalMultilinearSeries.ofScalars ℂ
      (fun n => ((qEulerProduct k).coeff n : ℂ))).le_radius_of_bound 1 (r := 1)
    intro n
    simp only [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
    rw [qEulerProduct_eq_expand k hk, coeff_expand]
    split_ifs with hd
    · by_cases hn : n / k ∈ Set.range pentagonal
      · obtain ⟨j, hj⟩ := hn
        rw [← hj, coeff_pentagonalSeries_pentagonal]
        simp [Int.coe_negOnePow]
      · simp [coeff_pentagonalSeries_eq_zero _ hn]
    · simp
  · exact one_pos
  · intro q hq
    have hq1 : ‖q‖ < 1 := by
      simpa only [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] using hq
    have hqk : ‖q ^ k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hq1 hk
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add]
    rw [qEulerProduct_eq_expand k hk]
    have hi : Function.Injective (k * ·) := mul_right_injective₀ hk
    apply (hi.hasSum_iff ?_).mp
    · refine (hasSum_eulerFunction_pentagonalSeries hqk).congr_fun fun n => ?_
      simp only [Function.comp_apply, coeff_expand_mul, pow_mul]
      congr 1
      by_cases hn : n ∈ Set.range pentagonal
      · obtain ⟨j, rfl⟩ := hn
        simp [coeff_pentagonalSeries_pentagonal, Int.coe_negOnePow]
      · simp [coeff_pentagonalSeries_eq_zero _ hn]
    · intro n hn
      have hd : ¬ k ∣ n := by simpa [dvd_def, eq_comm] using hn
      simp [coeff_expand_of_not_dvd _ _ _ hd]

private theorem expansion_congr (f g : ℂ → ℂ) (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hfg : f =ᶠ[𝓝 0] g) :
    expansion (pullback f hf) = expansion (pullback g hg) := by
  have he := (cusp_pullback f hf).trans (hfg.trans (cusp_pullback g hg).symm)
  ext n
  change (qExpansion 1 (fun τ : ℍ => f (Function.Periodic.qParam 1 τ))).coeff n =
    (qExpansion 1 (fun τ : ℍ => g (Function.Periodic.qParam 1 τ))).coeff n
  simp only [qExpansion_coeff]
  rw [he.iteratedDeriv_eq]

private theorem analytic_dissection (q : ℂ) (hq : ‖q‖ < 1)
    (h1 : eulerFunction q ≠ 0) (h2 : eulerFunction (q ^ 2) ≠ 0)
    (h3 : eulerFunction (q ^ 3) ≠ 0) (h4 : eulerFunction (q ^ 4) ≠ 0)
    (h6 : eulerFunction (q ^ 6) ≠ 0) (h9 : eulerFunction (q ^ 9) ≠ 0)
    (h12 : eulerFunction (q ^ 12) ≠ 0) (h18 : eulerFunction (q ^ 18) ≠ 0)
    (h36 : eulerFunction (q ^ 36) ≠ 0) :
    let f : ℕ → ℂ := fun k => eulerFunction (q ^ k)
    f 2 * f 3 ^ 4 * f 9 ^ 3 * f 12 ^ 4 * f 18 ^ 3 * f 36 ^ 3 =
      f 1 * f 3 ^ 2 * f 4 * f 12 ^ 2 * f 18 ^ 12 +
        q * f 1 * f 3 * f 4 * f 6 ^ 2 * f 9 ^ 3 * f 12 * f 18 ^ 6 * f 36 ^ 3 +
        q ^ 2 * f 1 * f 4 * f 6 ^ 4 * f 9 ^ 6 * f 36 ^ 6 := by
  let f : ℕ → ℂ := fun k => eulerFunction (q ^ k)
  have hk (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hq hk
  have diag (k : ℕ) (hk0 : k ≠ 0) :
      QPochhammer.qPochhammerInfRaw (q ^ k) (q ^ k) = f k :=
    QPochhammer.qPochhammerInfRaw_eq_eulerFunction (hk k hk0)
  have negDiag (k : ℕ) (hk0 : k ≠ 0) :
      QPochhammer.qPochhammerInfRaw (-q ^ k) (-q ^ k) =
        f (2 * k) ^ 3 / (f k * f (4 * k)) := by
    have hs := QPochhammer.qPochhammerInfRaw_split (-q ^ k) (-q ^ k)
      (by simpa only [norm_neg] using hk k hk0) 2
    rw [Fin.prod_univ_two] at hs
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, mul_one,
      ← pow_two, neg_sq] at hs
    rw [hs, (ramanujan_psi_f_chi_eq_qPochhammer (q ^ k) (hk k hk0)).2.2.1]
    simp only [← pow_mul, mul_comm k 2, mul_comm k 4, diag k hk0,
      diag (2 * k) (by omega), diag (4 * k) (by omega)]
    ring
  have hn1 := negDiag 1 one_ne_zero
  have hn3 := negDiag 3 (by decide)
  have hn9 := negDiag 9 (by decide)
  have hi := eulerFunction_one_div_two_sq_eq (-q) (by simpa only [norm_neg] using hq)
  norm_num only [QPochhammer.qPochhammerInf] at hi
  simp only [dite_false] at hi
  simp only [(by decide : Even (2 : ℕ)).neg_pow, (by decide : Even (6 : ℕ)).neg_pow,
    (by decide : Even (18 : ℕ)).neg_pow, (by decide : Odd (3 : ℕ)).neg_pow,
    (by decide : Odd (9 : ℕ)).neg_pow, pow_one, hn3, hn9, diag 2 (by decide),
    diag 6 (by decide), diag 18 (by decide)] at hi
  simp only [pow_one] at hn1
  rw [hn1] at hi
  have hquot : f 2 / (f 1 * f 4) =
      f 18 ^ 9 / (f 3 ^ 2 * f 9 ^ 3 * f 12 ^ 2 * f 36 ^ 3) +
        q * f 6 ^ 2 * f 18 ^ 3 / (f 3 ^ 3 * f 12 ^ 3) +
        q ^ 2 * f 6 ^ 4 * f 9 ^ 3 * f 36 ^ 3 / (f 3 ^ 4 * f 12 ^ 4 * f 18 ^ 3) := by
    convert hi using 1 <;> dsimp only [f]
    all_goals field_simp [h1, h2, h3, h4, h6, h9, h12, h18, h36]
    ring
  dsimp only
  have hc := congrArg (fun t : ℂ =>
    t * (f 1 * f 3 ^ 4 * f 4 * f 9 ^ 3 * f 12 ^ 4 * f 18 ^ 3 * f 36 ^ 3)) hquot
  dsimp only [f] at hc ⊢
  field_simp [h1, h2, h3, h4, h6, h9, h12, h18, h36] at hc
  simp only [pow_one]
  linear_combination hc

local notation "𝔣" => qEulerProduct

/-- **3-dissection of $f_2 / (f_1 f_4)$.** Let $f_k = \prod_{m \ge 1} (1 - q^{km})$ denote the
Euler products in $\mathbb{Z}[[q]]$. Then
$f_2 f_3^4 f_9^3 f_{12}^4 f_{18}^3 f_{36}^3 = f_1 f_3^2 f_4 f_{12}^2 f_{18}^{12} +
q f_1 f_3 f_4 f_6^2 f_9^3 f_{12} f_{18}^6 f_{36}^3 + q^2 f_1 f_4 f_6^4 f_9^6 f_{36}^6$.

Since each $f_k$ with $k \ge 1$ has constant term $1$, dividing both sides by
$f_1 f_3^4 f_4 f_9^3 f_{12}^4 f_{18}^3 f_{36}^3$ shows that this is equivalent to
$f_2 / (f_1 f_4) = f_{18}^9 / (f_3^2 f_9^3 f_{12}^2 f_{36}^3) +
q f_6^2 f_{18}^3 / (f_3^3 f_{12}^3) + q^2 f_6^4 f_9^3 f_{36}^3 / (f_3^4 f_{12}^4 f_{18}^3)$.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 7 (`jis-2024-24.4.7-lem-7`). -/
public theorem f2_div_f1_f4_dissection :
    𝔣 2 * 𝔣 3 ^ 4 * 𝔣 9 ^ 3 * 𝔣 12 ^ 4 * 𝔣 18 ^ 3 * 𝔣 36 ^ 3 =
      𝔣 1 * 𝔣 3 ^ 2 * 𝔣 4 * 𝔣 12 ^ 2 * 𝔣 18 ^ 12
      + X * 𝔣 1 * 𝔣 3 * 𝔣 4 * 𝔣 6 ^ 2 * 𝔣 9 ^ 3 * 𝔣 12 * 𝔣 18 ^ 6 * 𝔣 36 ^ 3
      + X ^ 2 * 𝔣 1 * 𝔣 4 * 𝔣 6 ^ 4 * 𝔣 9 ^ 6 * 𝔣 36 ^ 6
    := by
  have hE (k : ℕ) (hk : k ≠ 0) : AnalyticAt ℂ (fun q : ℂ => eulerFunction (q ^ k)) 0 :=
    (euler_powerSeries k hk).analyticAt
  let E (k : ℕ) (hk : k ≠ 0) : analyticCusp :=
    pullback (fun q : ℂ => eulerFunction (q ^ k)) (hE k hk)
  have hmapE (k : ℕ) (hk : k ≠ 0) : expansion (E k hk) = map (Int.castRingHom ℂ) (𝔣 k) :=
    expansion_pullback _ _ (euler_powerSeries k hk)
  have hxF : HasFPowerSeriesOnBall (fun q : ℂ => q)
      (.ofScalars ℂ (fun n => ((X : ℤ⟦X⟧).coeff n : ℂ))) 0 1 := by
    constructor
    · apply (FormalMultilinearSeries.ofScalars ℂ
        (fun n => ((X : ℤ⟦X⟧).coeff n : ℂ))).le_radius_of_bound 1 (r := 1)
      intro n
      simp only [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow,
        mul_one, coeff_X]
      split_ifs <;> norm_num
    · exact one_pos
    · intro q _
      simpa +contextual [FormalMultilinearSeries.ofScalars_apply_eq, coeff_X, smul_eq_mul,
        ite_mul, zero_mul] using (hasSum_ite_eq (1 : ℕ) q)
  let x := pullback (fun q : ℂ => q) hxF.analyticAt
  have hmapx : expansion x = (X : ℂ⟦X⟧) := by
    simpa only [map_X] using expansion_pullback _ _ hxF
  let L := E 2 (by decide) * E 3 (by decide) ^ 4 * E 9 (by decide) ^ 3 *
    E 12 (by decide) ^ 4 * E 18 (by decide) ^ 3 * E 36 (by decide) ^ 3
  let R := E 1 (by decide) * E 3 (by decide) ^ 2 * E 4 (by decide) *
      E 12 (by decide) ^ 2 * E 18 (by decide) ^ 12 +
    x * E 1 (by decide) * E 3 (by decide) * E 4 (by decide) * E 6 (by decide) ^ 2 *
      E 9 (by decide) ^ 3 * E 12 (by decide) * E 18 (by decide) ^ 6 * E 36 (by decide) ^ 3 +
    x ^ 2 * E 1 (by decide) * E 4 (by decide) * E 6 (by decide) ^ 4 *
      E 9 (by decide) ^ 6 * E 36 (by decide) ^ 6
  have nz (k : ℕ) (hk : k ≠ 0) :
      ∀ᶠ q : ℂ in 𝓝 0, eulerFunction (q ^ k) ≠ 0 :=
    (hE k hk).continuousAt.eventually_ne (by
      have hc := (euler_powerSeries k hk).hasFPowerSeriesAt.coeff_zero
      have hz : eulerFunction ((0 : ℂ) ^ k) = 1 := by
        simpa [FormalMultilinearSeries.ofScalars_apply_eq, coeff_zero_eq_constantCoeff,
          constantCoeff_qEulerProduct (Nat.one_le_iff_ne_zero.mpr hk)] using (hc (fun _ => 0)).symm
      rw [hz]
      exact one_ne_zero)
  have hL := (hE 2 (by decide)).mul ((hE 3 (by decide)).pow 4)
  have hL := hL.mul ((hE 9 (by decide)).pow 3)
  have hL := hL.mul ((hE 12 (by decide)).pow 4)
  have hL := hL.mul ((hE 18 (by decide)).pow 3)
  have hL := hL.mul ((hE 36 (by decide)).pow 3)
  have hR0 := (hE 1 (by decide)).mul ((hE 3 (by decide)).pow 2)
  have hR0 := hR0.mul (hE 4 (by decide))
  have hR0 := hR0.mul ((hE 12 (by decide)).pow 2)
  have hR0 := hR0.mul ((hE 18 (by decide)).pow 12)
  have hR1 := hxF.analyticAt.mul (hE 1 (by decide))
  have hR1 := hR1.mul (hE 3 (by decide))
  have hR1 := hR1.mul (hE 4 (by decide))
  have hR1 := hR1.mul ((hE 6 (by decide)).pow 2)
  have hR1 := hR1.mul ((hE 9 (by decide)).pow 3)
  have hR1 := hR1.mul (hE 12 (by decide))
  have hR1 := hR1.mul ((hE 18 (by decide)).pow 6)
  have hR1 := hR1.mul ((hE 36 (by decide)).pow 3)
  have hR2 := (hxF.analyticAt.pow 2).mul (hE 1 (by decide))
  have hR2 := hR2.mul (hE 4 (by decide))
  have hR2 := hR2.mul ((hE 6 (by decide)).pow 4)
  have hR2 := hR2.mul ((hE 9 (by decide)).pow 6)
  have hR2 := hR2.mul ((hE 36 (by decide)).pow 6)
  have hR := (hR0.add hR1).add hR2
  have he : expansion L = expansion R := by
    apply expansion_congr _ _ hL hR
    filter_upwards [nz 1 (by decide), nz 2 (by decide), nz 3 (by decide), nz 4 (by decide),
      nz 6 (by decide), nz 9 (by decide), nz 12 (by decide), nz 18 (by decide),
      nz 36 (by decide), Metric.ball_mem_nhds (0 : ℂ) one_pos]
      with q h1 h2 h3 h4 h6 h9 h12 h18 h36 hq
    exact analytic_dissection q (by simpa [Metric.mem_ball, dist_zero_right] using hq)
      (by simpa only [pow_one] using h1) h2 h3 h4 h6 h9 h12 h18 h36
  apply (PowerSeries.map_injective (Int.castRingHom ℂ) (Int.cast_injective (α := ℂ)))
  simpa only [L, R, map_mul, map_pow, map_add, hmapE, hmapx, map_X] using he

end

end MetaMathlibExt

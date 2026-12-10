/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.AspirationDynamics
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith

/-!
# Aspiration-independent sigma rule

The stationary average abundance has a first-order sigma rule on a finite nonempty regular
network with positive game size, differentiable decision functions valued in `(0, 1)` and
positive derivatives. The proof uses stationary balance, continuous stationary weights and
strategy relabelling to obtain coefficients independent of payoffs and aspirations.

Source: B. Wu and L. Zhou, "Individualised aspiration dynamics: Calculation by proofs",
PLoS Computational Biology 14(9) (2018), e1006035, Lemmas 1–2, Theorem 1 and Eqs. (1)–(9),
https://doi.org/10.1371/journal.pcbi.1006035.
-/

@[expose] public section

namespace WantedExt.Biology.AspirationIndependentSigmaRuleWanted

open Domains.Biology.Ecology.AspirationDynamics
open Matrix Filter Topology Finset

/-- Stationary average abundance of strategy `A`, using the unique stationary probability
vector supplied by `averageAbundance_eq_half`. -/
noncomputable def stationaryAverageAbundance {N : ℕ} (hN : 0 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {d : ℕ}
    (hG : G.IsRegularOfDegree (d - 1)) (a b : ℕ → ℝ) (e : Fin N → ℝ)
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) (β : ℝ) : ℝ :=
  averageAbundance (Classical.choose
    (averageAbundance_eq_half hN G hG a b e g hg β).2.2.2.2.1.exists)

private theorem stationary_abundance_zero {N d : ℕ} (hN : 0 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (d - 1))
    (a b : ℕ → ℝ) (e : Fin N → ℝ) (g : Fin N → ℝ → ℝ)
    (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) :
    stationaryAverageAbundance hN G hG a b e g hg 0 = 1 / 2 := by
  let result := averageAbundance_eq_half hN G hG a b e g hg 0
  have hκ := Classical.choose_spec result.2.2.2.2.1.exists
  exact (result.2.2.2.2.2 _ hκ.1 hκ.2.1 hκ.2.2).1 rfl

private theorem augmented_isUnit {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : P.IsPrimitive) :
    IsUnit (1 - P + Matrix.of (fun _ _ => (1 : ℝ))) := by
  classical
  obtain ⟨κ, hκ0, hκ1, hκP⟩ :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary hP
  let A := 1 - P + Matrix.of (fun _ _ => (1 : ℝ))
  have hker : ∀ w : S → ℝ, w ᵥ* A = 0 → w = 0 := by
    intro w hw
    have hJ : w ᵥ* Matrix.of (fun (_ _ : S) => (1 : ℝ)) = (fun _ : S => ∑ s, w s) := by
      ext s
      simp [Matrix.vecMul, dotProduct]
    have heq : w - w ᵥ* P + (fun _ => ∑ s, w s) = 0 := by
      simpa only [A, Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one, hJ] using hw
    have hmass : ∑ s, (w ᵥ* P) s = ∑ s, w s := by
      simp only [Matrix.vecMul, dotProduct]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, Matrix.sum_row_of_mem_rowStochastic hP, mul_one]
    have hsum := congrArg (fun v : S → ℝ => ∑ s, v s) heq
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_zero, hmass, sub_self, zero_add] at hsum
    have hw1 : ∑ s, w s = 0 :=
      (mul_eq_zero.mp hsum).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    have hwP : w ᵥ* P = w := by
      ext s
      have hs := congrFun heq s
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, hw1, add_zero] at hs
      exact (sub_eq_zero.mp hs).symm
    have hu1 : ∑ s, (w + κ) s = 1 := by
      simpa [Finset.sum_add_distrib, hw1] using hκ1
    have huP : (w + κ) ᵥ* P = w + κ := by
      rw [Matrix.add_vecMul, hwP, hκP]
    have hu := MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique
      hP hp hκ0 hκ1 hκP hu1 huP
    exact add_eq_right.mp hu.symm
  apply Matrix.vecMul_injective_iff_isUnit.mp
  intro u v huv
  change u ᵥ* A = v ᵥ* A at huv
  have hz : (u - v) ᵥ* A = 0 := by rw [Matrix.sub_vecMul, huv, sub_self]
  exact sub_eq_zero.mp (hker (u - v) hz)

private theorem stationary_inverse {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : Matrix S S ℝ) (hP : P ∈ Matrix.rowStochastic ℝ S) (hp : P.IsPrimitive)
    (κ : S → ℝ) (hκ1 : ∑ s, κ s = 1) (hκP : κ ᵥ* P = κ) :
    κ = (fun _ : S => 1) ᵥ* (1 - P + Matrix.of (fun _ _ => (1 : ℝ)))⁻¹ := by
  classical
  let A := 1 - P + Matrix.of (fun _ _ => (1 : ℝ))
  have hJ : κ ᵥ* Matrix.of (fun (_ _ : S) => (1 : ℝ)) = (fun _ : S => 1) := by
    ext s
    simp [Matrix.vecMul, dotProduct, hκ1]
  have hA : κ ᵥ* A = (fun _ : S => 1) := by
    simp only [A, Matrix.vecMul_add, Matrix.vecMul_sub, Matrix.vecMul_one, hκP, sub_self,
      zero_add, hJ]
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp (augmented_isUnit P hP hp)
  have heq := congrArg (fun w : S → ℝ => w ᵥ* A⁻¹) hA
  simpa only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one] using heq

private theorem continuous_stationary {S : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    (P : ℝ → Matrix S S ℝ) (hP : Continuous P)
    (hprob : ∀ β, P β ∈ Matrix.rowStochastic ℝ S) (hprim : ∀ β, (P β).IsPrimitive)
    (κ : ℝ → S → ℝ) (hκ1 : ∀ β, ∑ s, κ β s = 1)
    (hκP : ∀ β, κ β ᵥ* P β = κ β) : Continuous κ := by
  classical
  let A : ℝ → Matrix S S ℝ := fun β => 1 - P β + Matrix.of (fun _ _ => (1 : ℝ))
  have hA : Continuous A := (continuous_const.sub hP).add continuous_const
  have hrepr : κ = fun β => (fun _ : S => 1) ᵥ* (A β)⁻¹ := by
    funext β
    exact stationary_inverse (P β) (hprob β) (hprim β) (κ β) (hκ1 β) (hκP β)
  rw [hrepr]
  apply continuous_iff_continuousAt.mpr
  intro β
  have hdet : (A β).det ≠ 0 := isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (augmented_isUnit (P β) (hprob β) (hprim β)))
  have hi : ContinuousAt (fun M : Matrix S S ℝ => M⁻¹) (A β) :=
    continuousAt_matrix_inv _ (by
      change ContinuousAt (fun x : ℝ => Ring.inverse x) (A β).det
      simpa only [Ring.inverse_eq_inv] using continuousAt_inv₀ hdet)
  have hvm : Continuous (fun M : Matrix S S ℝ => (fun _ : S => 1) ᵥ* M) := by
    fun_prop
  exact hvm.continuousAt.comp (hi.comp hA.continuousAt)

private theorem continuous_mul_vanishing (f h : ℝ → ℝ) (h' : ℝ)
    (hf : ContinuousAt f 0) (hh : HasDerivAt h h' 0) (h0 : h 0 = 0) :
    HasDerivAt (fun β => f β * h β) (f 0 * h') 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have ht := (hf.tendsto.mono_left nhdsWithin_le_nhds).mul hh.tendsto_slope
  convert ht using 1
  funext β
  simp only [slope, h0, mul_zero, vsub_eq_sub, sub_zero, smul_eq_mul]
  ring

private theorem transition_continuous {N : ℕ} (π : (Fin N → Bool) → Fin N → ℝ)
    (e : Fin N → ℝ) (g : Fin N → ℝ → ℝ) (hg : ∀ i, Continuous (g i)) :
    Continuous (transitionMatrix π e g) := by
  classical
  apply continuous_matrix
  intro s t
  simp only [transitionMatrix, Matrix.of_apply]
  apply continuous_finsetSum
  intro i hi
  apply continuous_const.mul
  apply Continuous.add
  · exact Continuous.if_const _ ((hg i).comp (continuous_id.mul continuous_const)) continuous_const
  · exact Continuous.if_const _
      (continuous_const.sub ((hg i).comp (continuous_id.mul continuous_const))) continuous_const

private theorem selected_weights_continuous {N d : ℕ} (hN : 0 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (d - 1))
    (a b : ℕ → ℝ) (e : Fin N → ℝ) (g : Fin N → ℝ → ℝ)
    (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) (hg_diff : ∀ i, Differentiable ℝ (g i)) :
    Continuous (fun β => Classical.choose
      (averageAbundance_eq_half hN G hG a b e g hg β).2.2.2.2.1.exists) := by
  classical
  apply continuous_stationary (transitionMatrix (payoff G a b) e g)
    (transition_continuous _ _ _ (fun i => (hg_diff i).continuous))
    (fun β => (averageAbundance_eq_half hN G hG a b e g hg β).1)
    (fun β => (averageAbundance_eq_half hN G hG a b e g hg β).2.2.2.1)
  · intro β
    exact (Classical.choose_spec
      (averageAbundance_eq_half hN G hG a b e g hg β).2.2.2.2.1.exists).2.1
  · intro β
    exact (Classical.choose_spec
      (averageAbundance_eq_half hN G hG a b e g hg β).2.2.2.2.1.exists).2.2

private def spin {N : ℕ} (s : Fin N → Bool) (i : Fin N) : ℝ :=
  if s i then 1 else -1

private theorem spin_switch {N : ℕ} (s : Fin N → Bool) (i j : Fin N) :
    spin (switchAt s j) i = if j = i then -spin s i else spin s i := by
  by_cases h : j = i
  · subst j
    cases hs : s i <;> simp [spin, switchAt_apply_self, hs]
  · simp [spin, switchAt_apply_of_ne (Ne.symm h), h]

private theorem transition_spin {N : ℕ} (hN : 0 < N)
    (π : (Fin N → Bool) → Fin N → ℝ) (e : Fin N → ℝ) (g : Fin N → ℝ → ℝ)
    (β : ℝ) (s : Fin N → Bool) (i : Fin N) :
    (∑ t, transitionMatrix π e g β s t * spin t i) =
      spin s i - 2 * (N : ℝ)⁻¹ * g i (β * (e i - π s i)) * spin s i := by
  classical
  simp only [transitionMatrix, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hterm : ∀ j : Fin N,
      (N : ℝ)⁻¹ *
        (g j (β * (e j - π s j)) * spin (switchAt s j) i +
          (1 - g j (β * (e j - π s j))) * spin s i) =
      (N : ℝ)⁻¹ * spin s i +
        if j = i then -(2 * (N : ℝ)⁻¹ * g i (β * (e i - π s i)) * spin s i) else 0 := by
    intro j
    rw [spin_switch]
    by_cases h : j = i
    · subst j
      simp only [ite_true]
      ring
    · simp only [h, ite_false]
      ring
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  simp_rw [hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  field_simp
  ring

private theorem stationary_spin_balance {N : ℕ} (hN : 0 < N)
    (π : (Fin N → Bool) → Fin N → ℝ) (e : Fin N → ℝ) (g : Fin N → ℝ → ℝ)
    (β : ℝ) (κ : (Fin N → Bool) → ℝ)
    (hκP : κ ᵥ* transitionMatrix π e g β = κ) (i : Fin N) :
    (∑ s, κ s * g i (β * (e i - π s i)) * spin s i) = 0 := by
  classical
  have hs := congrArg (fun w : (Fin N → Bool) → ℝ => ∑ t, w t * spin t i) hκP
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul] at hs
  rw [Finset.sum_comm] at hs
  simp_rw [mul_assoc, ← Finset.mul_sum, transition_spin hN] at hs
  have hfactor :
      (∑ s, κ s * (spin s i - 2 * (N : ℝ)⁻¹ * g i (β * (e i - π s i)) * spin s i)) =
      (∑ s, κ s * spin s i) -
        (2 * (N : ℝ)⁻¹) * (∑ s, κ s * g i (β * (e i - π s i)) * spin s i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    ring
  rw [hfactor] at hs
  have hz : (2 * (N : ℝ)⁻¹) * (∑ s, κ s * g i (β * (e i - π s i)) * spin s i) = 0 := by
    linarith
  exact (mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num)
    (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne')))

private theorem abundance_spin {N : ℕ} (hN : 0 < N) (κ : (Fin N → Bool) → ℝ)
    (hκ1 : ∑ s, κ s = 1) :
    averageAbundance κ = 1 / 2 + (2 * (N : ℝ))⁻¹ * ∑ i, ∑ s, κ s * spin s i := by
  classical
  have hcount : ∀ s : Fin N → Bool,
      (∑ i, spin s i) = 2 * (#{i | s i} : ℝ) - N := by
    intro s
    have hterm : ∀ i, spin s i = 2 * (if s i then (1 : ℝ) else 0) - 1 := by
      intro i
      cases hs : s i <;> norm_num [spin, hs]
    simp_rw [hterm]
    simp [Finset.sum_sub_distrib, Finset.sum_ite, mul_comm]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hcount]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hκ1, one_mul]
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold averageAbundance
  simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
  field_simp
  ring_nf
  rw [← Finset.sum_mul]

private theorem coordinate_response {N : ℕ} (hN : 0 < N)
    (π : (Fin N → Bool) → Fin N → ℝ) (e : Fin N → ℝ) (g : Fin N → ℝ → ℝ)
    (hg0 : ∀ i, 0 < g i 0) (hg_diff : ∀ i, Differentiable ℝ (g i))
    (κ : ℝ → (Fin N → Bool) → ℝ) (hκ : Continuous κ)
    (hκP : ∀ β, κ β ᵥ* transitionMatrix π e g β = κ β) (i : Fin N) :
    HasDerivAt (fun β => ∑ s, κ β s * spin s i)
      ((deriv (g i) 0 / g i 0) * ∑ s, κ 0 s * spin s i * π s i) 0 := by
  classical
  have hm : ∀ β, (∑ s, κ β s * spin s i) =
      -(∑ s, κ β s * spin s i * (g i (β * (e i - π s i)) - g i 0)) / g i 0 := by
    intro β
    have hb := stationary_spin_balance hN π e g β (κ β) (hκP β) i
    have hr : (∑ s, κ β s * spin s i * (g i (β * (e i - π s i)) - g i 0)) =
        -(∑ s, κ β s * spin s i) * g i 0 := by
      calc
        _ = (∑ s, κ β s * g i (β * (e i - π s i)) * spin s i) -
            (∑ s, κ β s * spin s i) * g i 0 := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro s hs
          ring
        _ = _ := by rw [hb]; ring
    rw [hr]
    simp [neg_mul, (hg0 i).ne']
  have hneutral : (∑ s, κ 0 s * spin s i) = 0 := by
    have hb := stationary_spin_balance hN π e g 0 (κ 0) (hκP 0) i
    simp only [zero_mul] at hb
    have heq : (∑ s, κ 0 s * g i 0 * spin s i) =
        (∑ s, κ 0 s * spin s i) * g i 0 := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      ring
    rw [heq] at hb
    exact (mul_eq_zero.mp hb).resolve_right (hg0 i).ne'
  have hR : HasDerivAt
      (fun β => ∑ s, κ β s * spin s i * (g i (β * (e i - π s i)) - g i 0))
      (∑ s, (κ 0 s * spin s i) * (deriv (g i) 0 * (e i - π s i))) 0 := by
    apply HasDerivAt.fun_sum
    intro s hs
    apply continuous_mul_vanishing
    · exact (((continuous_apply s).comp hκ).mul continuous_const).continuousAt
    · have hgi : HasDerivAt (g i) (deriv (g i) 0) (0 * (e i - π s i)) := by
        simpa only [zero_mul] using ((hg_diff i) 0).hasDerivAt
      have hd := (hgi.comp 0
        ((hasDerivAt_id 0).mul_const (e i - π s i))).sub_const (g i 0)
      convert hd using 1 <;> simp
    · simp
  have hder : (∑ s, (κ 0 s * spin s i) * (deriv (g i) 0 * (e i - π s i))) =
      -(deriv (g i) 0 * ∑ s, κ 0 s * spin s i * π s i) := by
    calc
      _ = deriv (g i) 0 *
          ((∑ s, κ 0 s * spin s i) * e i - ∑ s, κ 0 s * spin s i * π s i) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s hs
        ring
      _ = _ := by rw [hneutral]; ring
  rw [hder] at hR
  have hfun : (fun β => ∑ s, κ β s * spin s i) =
      (fun β => -(∑ s, κ β s * spin s i * (g i (β * (e i - π s i)) - g i 0)) / g i 0) :=
    funext hm
  rw [hfun]
  convert hR.neg.div_const (g i 0) using 1; ring

private theorem abundance_response {N : ℕ} (hN : 0 < N)
    (π : (Fin N → Bool) → Fin N → ℝ) (e : Fin N → ℝ) (g : Fin N → ℝ → ℝ)
    (hg0 : ∀ i, 0 < g i 0) (hg_diff : ∀ i, Differentiable ℝ (g i))
    (κ : ℝ → (Fin N → Bool) → ℝ) (hκ : Continuous κ)
    (hκ1 : ∀ β, ∑ s, κ β s = 1)
    (hκP : ∀ β, κ β ᵥ* transitionMatrix π e g β = κ β) :
    HasDerivAt (fun β => averageAbundance (κ β))
      ((2 * (N : ℝ))⁻¹ * ∑ i,
        (deriv (g i) 0 / g i 0) * ∑ s, κ 0 s * spin s i * π s i) 0 := by
  classical
  have hfun : (fun β => averageAbundance (κ β)) =
      (fun β => 1 / 2 + (2 * (N : ℝ))⁻¹ * ∑ i, ∑ s, κ β s * spin s i) := by
    funext β
    exact abundance_spin hN (κ β) (hκ1 β)
  rw [hfun]
  exact ((HasDerivAt.fun_sum (fun i _ =>
    coordinate_response hN π e g hg0 hg_diff κ hκ hκP i)).const_mul _).const_add _

private noncomputable def neutralWeights {N : ℕ} (hN : 0 < N)
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) : (Fin N → Bool) → ℝ :=
  Classical.choose (MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary
    (transitionMatrix_mem_rowStochastic (π := fun _ _ => 0) (e := fun _ => 0) (β := 0)
      hN (fun i x => Set.Ioo_subset_Icc_self (hg i x))))

private theorem neutral_spec {N : ℕ} (hN : 0 < N)
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) :
    (∀ s, 0 ≤ neutralWeights hN g hg s) ∧ (∑ s, neutralWeights hN g hg s) = 1 ∧
      neutralWeights hN g hg ᵥ* transitionMatrix (fun _ _ => 0) (fun _ => 0) g 0 =
        neutralWeights hN g hg := by
  exact Classical.choose_spec
    (MathlibExt.Probability.FiniteMarkovChainConvergence.exists_stationary
      (transitionMatrix_mem_rowStochastic (π := fun _ _ => 0) (e := fun _ => 0) (β := 0)
        hN (fun i x => Set.Ioo_subset_Icc_self (hg i x))))

private theorem neutral_relabel {N : ℕ} (hN : 0 < N)
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) (s : Fin N → Bool) :
    neutralWeights hN g hg (relabel s) = neutralWeights hN g hg s := by
  classical
  let κ := neutralWeights hN g hg
  let P := transitionMatrix (fun (_ : Fin N → Bool) _ => 0) (fun _ => 0) g 0
  have hspec := neutral_spec hN g hg
  have hsym : P.submatrix relabel relabel = P := by
    ext s t
    exact transitionMatrix_relabel (fun _ _ => 0) (fun _ => 0) g 0 s t
  have hκ1 : ∑ s, (κ ∘ relabel) s = 1 := by
    change (∑ s, κ (relabel s)) = 1
    rw [Equiv.sum_comp]
    exact hspec.2.1
  have hκP : (κ ∘ relabel) ᵥ* P = κ ∘ relabel := by
    rw [← hsym, Matrix.submatrix_vecMul_equiv, Function.comp_assoc,
      Equiv.self_comp_symm, Function.comp_id, hspec.2.2]
  have heq := MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique
    (transitionMatrix_mem_rowStochastic (π := fun _ _ => 0) (e := fun _ => 0) (β := 0)
      hN (fun i x => Set.Ioo_subset_Icc_self (hg i x)))
    (isPrimitive_transitionMatrix (π := fun _ _ => 0) (e := fun _ => 0) (β := 0) hN hg)
    hspec.1 hspec.2.1 hspec.2.2 hκ1 hκP
  exact (congrFun heq s).symm

private theorem stationary_response {N d : ℕ} (hN : 0 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (d - 1))
    (a b : ℕ → ℝ) (e : Fin N → ℝ) (g : Fin N → ℝ → ℝ)
    (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) (hg_diff : ∀ i, Differentiable ℝ (g i)) :
    HasDerivAt (stationaryAverageAbundance hN G hG a b e g hg)
      ((2 * (N : ℝ))⁻¹ * ∑ i, (deriv (g i) 0 / g i 0) *
        ∑ s, neutralWeights hN g hg s * spin s i * payoff G a b s i) 0 := by
  classical
  let κ := fun β => Classical.choose
    (averageAbundance_eq_half hN G hG a b e g hg β).2.2.2.2.1.exists
  have hspec : ∀ β, (∀ s, 0 ≤ κ β s) ∧ (∑ s, κ β s) = 1 ∧
      κ β ᵥ* transitionMatrix (payoff G a b) e g β = κ β := by
    intro β
    exact Classical.choose_spec
      (averageAbundance_eq_half hN G hG a b e g hg β).2.2.2.2.1.exists
  have hP0 : transitionMatrix (payoff G a b) e g 0 =
      transitionMatrix (fun _ _ => 0) (fun _ => 0) g 0 := by
    simp only [transitionMatrix, zero_mul]
  have hstat : κ 0 ᵥ* transitionMatrix (fun _ _ => 0) (fun _ => 0) g 0 = κ 0 := by
    rw [← hP0]
    exact (hspec 0).2.2
  have hn := neutral_spec hN g hg
  have heq := MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_unique
    (transitionMatrix_mem_rowStochastic (π := fun _ _ => 0) (e := fun _ => 0) (β := 0)
      hN (fun i x => Set.Ioo_subset_Icc_self (hg i x)))
    (isPrimitive_transitionMatrix (π := fun _ _ => 0) (e := fun _ => 0) (β := 0) hN hg)
    (hspec 0).1 (hspec 0).2.1 hstat hn.2.1 hn.2.2
  have hr := abundance_response hN (payoff G a b) e g (fun i => (hg i 0).1)
    hg_diff κ (selected_weights_continuous hN G hG a b e g hg hg_diff)
    (fun β => (hspec β).2.1) (fun β => (hspec β).2.2)
  change HasDerivAt (fun β => averageAbundance (κ β)) _ 0
  simpa only [heq] using hr

private def countA {N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (s : Fin N → Bool) (i : Fin N) : ℕ :=
  #{j ∈ G.neighborFinset i | s j}

private theorem countA_lt {N d : ℕ} (hd : 0 < d)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (d - 1))
    (s : Fin N → Bool) (i : Fin N) : countA G s i < d := by
  have h := Finset.card_filter_le (G.neighborFinset i) (fun j => s j = true)
  rw [SimpleGraph.card_neighborFinset_eq_degree, hG.degree_eq i] at h
  unfold countA
  omega

private theorem countA_relabel {N d : ℕ}
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (d - 1))
    (s : Fin N → Bool) (i : Fin N) : countA G (relabel s) i = d - 1 - countA G s i := by
  have h := Finset.card_filter_add_card_filter_not (s := G.neighborFinset i)
    (p := fun j => s j = true)
  rw [SimpleGraph.card_neighborFinset_eq_degree, hG.degree_eq i] at h
  simp only [Bool.not_eq_true] at h
  simp only [countA, relabel_apply, Bool.not_eq_true']
  omega

private theorem payoff_response {N d : ℕ} (hN : 0 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (d - 1))
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1)
    (a b : ℕ → ℝ) (i : Fin N) :
    (∑ s, neutralWeights hN g hg s * spin s i * payoff G a b s i) =
      ∑ s, if s i then neutralWeights hN g hg s *
        (a (countA G s i) - b (d - 1 - countA G s i)) else 0 := by
  classical
  let ν := neutralWeights hN g hg
  have hB : (∑ s, if s i then (0 : ℝ) else ν s * b (countA G s i)) =
      ∑ s, if s i then ν s * b (d - 1 - countA G s i) else 0 := by
    calc
      _ = ∑ s, if relabel s i then (0 : ℝ) else ν (relabel s) * b (countA G (relabel s) i) :=
        (Equiv.sum_comp relabel (fun s => if s i then (0 : ℝ) else ν s * b (countA G s i))).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        simp only [ν, neutral_relabel, countA_relabel G hG, relabel_apply]
        cases hsi : s i <;> simp
  calc
    _ = (∑ s, if s i then ν s * a (countA G s i) else 0) -
        (∑ s, if s i then (0 : ℝ) else ν s * b (countA G s i)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      cases hsi : s i <;> simp [spin, payoff, countA, hsi, ν]
    _ = _ := by
      rw [hB, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro s hs
      cases hsi : s i <;> simp [mul_sub, ν]

private noncomputable def sigmaCoefficients {N d : ℕ} (hN : 0 < N)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) (k : Fin d) : ℝ :=
  (2 * (N : ℝ))⁻¹ * ∑ i, (deriv (g i) 0 / g i 0) *
    ∑ s, if s i = true ∧ countA G s i = k.val then neutralWeights hN g hg s else 0

private theorem response_as_sigma {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (d - 1))
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1) (a b : ℕ → ℝ) :
    (∑ k : Fin d, sigmaCoefficients hN G g hg k * (a k.val - b (d - 1 - k.val))) =
      (2 * (N : ℝ))⁻¹ * ∑ i, (deriv (g i) 0 / g i 0) *
        ∑ s, neutralWeights hN g hg s * spin s i * payoff G a b s i := by
  classical
  have hsplit : ∀ k : Fin d,
      sigmaCoefficients hN G g hg k * (a k.val - b (d - 1 - k.val)) =
      (2 * (N : ℝ))⁻¹ * ∑ i, (deriv (g i) 0 / g i 0) *
        ∑ s, (if s i = true ∧ countA G s i = k.val then neutralWeights hN g hg s else 0) *
          (a k.val - b (d - 1 - k.val)) := by
    intro k
    simp only [sigmaCoefficients, mul_assoc, Finset.sum_mul]
  simp_rw [hsplit]
  rw [← Finset.mul_sum]
  apply congrArg (fun x : ℝ => (2 * (N : ℝ))⁻¹ * x)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_sum, payoff_response hN G hG g hg a b i]
  apply congrArg (fun x : ℝ => (deriv (g i) 0 / g i 0) * x)
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases hsi : s i = true
  · let k : Fin d := ⟨countA G s i, countA_lt hd G hG s i⟩
    rw [Finset.sum_eq_single k]
    · simp [hsi, k]
    · intro j hj hjk
      have hne : countA G s i ≠ j.val := fun heq => hjk (Fin.ext heq.symm)
      simp [hsi, hne]
    · simp
  · simp [hsi]

private theorem sigma_ne_zero {N d : ℕ} (hN : 0 < N) (hd : 0 < d)
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hG : G.IsRegularOfDegree (d - 1))
    (g : Fin N → ℝ → ℝ) (hg : ∀ i x, g i x ∈ Set.Ioo 0 1)
    (hg_deriv : ∀ i x, 0 < deriv (g i) x) :
    (sigmaCoefficients hN G g hg : Fin d → ℝ) ≠ 0 := by
  classical
  let k : Fin d := ⟨d - 1, by omega⟩
  have hn := neutral_spec hN g hg
  have hpos : ∀ s, 0 < neutralWeights hN g hg s :=
    MathlibExt.Probability.FiniteMarkovChainConvergence.stationary_pos
      (isPrimitive_transitionMatrix (π := fun _ _ => 0) (e := fun _ => 0) (β := 0) hN hg)
      hn.1 hn.2.1 hn.2.2
  have hsum : ∀ i : Fin N, 0 < ∑ s,
      if s i = true ∧ countA G s i = k.val then neutralWeights hN g hg s else 0 := by
    intro i
    have hnonneg : ∀ s : Fin N → Bool, 0 ≤
        (if s i = true ∧ countA G s i = k.val then neutralWeights hN g hg s else 0) := by
      intro s
      split_ifs
      · exact hn.1 s
      · exact le_rfl
    have hle := Finset.single_le_sum (fun s _ => hnonneg s)
      (Finset.mem_univ (fun _ : Fin N => true))
    have hcount : countA G (fun _ => true) i = k.val := by
      simp [countA, k, SimpleGraph.card_neighborFinset_eq_degree, hG.degree_eq i]
    simp only [hcount, and_self, ite_true] at hle
    exact (hpos (fun _ => true)).trans_le hle
  have hσ : 0 < sigmaCoefficients hN G g hg k := by
    unfold sigmaCoefficients
    apply mul_pos (inv_pos.mpr (mul_pos (by norm_num) (Nat.cast_pos.mpr hN)))
    apply Finset.sum_pos
    · intro i hi
      exact mul_pos (div_pos (hg_deriv i 0) (hg i 0).1) (hsum i)
    · exact Finset.univ_nonempty_iff.mpr ⟨⟨0, hN⟩⟩
  intro hz
  have hzero : sigmaCoefficients hN G g hg k = 0 := by
    rw [hz]
    rfl
  linarith

private theorem positive_derivative (f : ℝ → ℝ) (c : ℝ)
    (hf : HasDerivAt f c 0) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 < β → β < ε → f 0 < f β := by
  have hs : ∀ᶠ β in 𝓝[>] (0 : ℝ), 0 < slope f 0 β :=
    hf.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0) |>.eventually (eventually_gt_nhds hc)
  rw [eventually_nhdsWithin_iff] at hs
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp hs
  refine ⟨ε, hε, fun β hβ hβε => ?_⟩
  have hmem : β ∈ Metric.ball (0 : ℝ) ε := by
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hβ] using hβε
  have hsl := hball β hmem hβ
  simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul] at hsl
  have hdiff : 0 < f β - f 0 := ((mul_pos_iff.mp hsl).resolve_right
    (fun h => (not_lt_of_ge (inv_pos.mpr hβ).le) h.1)).2
  linarith

/-- **Aspiration-independent sigma rule.** For a finite nonempty population on a regular
network of degree `d - 1`, with positive game size `d`, differentiable decision functions
`g i` satisfying `0 < g i x < 1` and `0 < deriv (g i) x` on the real line, there is a
nonzero vector of `d` coefficients depending only on the population, network and
decision functions. For every payoff pair `a, b` and every aspiration profile `e`, the
first-order change of the stationary average abundance at zero selection is
`∑ k : Fin d, σ k * (a k - b (d - 1 - k))`.

If this sum is positive, the average abundance of `A` exceeds `1/2` for all sufficiently
small positive selection intensities. Replacing arbitrary personal aspirations by any
homogeneous level gives the same derivative and hence the same first-order selection
criterion. A zero sum makes no claim about higher-order effects. The finite nonempty
population and positive game size make the source's population and game conventions explicit.

Source: B. Wu and L. Zhou, "Individualised aspiration dynamics: Calculation by proofs",
PLoS Computational Biology 14(9) (2018), e1006035, Lemmas 1–2, Theorem 1 and Eqs. (1)–(9),
https://doi.org/10.1371/journal.pcbi.1006035. -/
public theorem aspiration_independent_sigma_rule {N d : ℕ}
    (hN : 0 < N) (hd : 0 < d) (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree (d - 1)) (g : Fin N → ℝ → ℝ)
    (hg : ∀ i x, g i x ∈ Set.Ioo 0 1)
    (hg_diff : ∀ i, Differentiable ℝ (g i))
    (hg_deriv : ∀ i x, 0 < deriv (g i) x) :
    ∃ σ : Fin d → ℝ, σ ≠ 0 ∧ ∀ a b : ℕ → ℝ,
      (∀ e : Fin N → ℝ,
        HasDerivAt (stationaryAverageAbundance hN G hG a b e g hg)
          (∑ k : Fin d, σ k * (a k.val - b (d - 1 - k.val))) 0) ∧
      ((0 < ∑ k : Fin d, σ k * (a k.val - b (d - 1 - k.val))) →
        ∀ e : Fin N → ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ β : ℝ, 0 < β → β < ε →
          1 / 2 < stationaryAverageAbundance hN G hG a b e g hg β) ∧
      ∀ (e : Fin N → ℝ) (E : ℝ),
        deriv (stationaryAverageAbundance hN G hG a b e g hg) 0 =
          deriv (stationaryAverageAbundance hN G hG a b (fun _ => E) g hg) 0
    := by
  classical
  refine ⟨sigmaCoefficients hN G g hg, sigma_ne_zero hN hd G hG g hg hg_deriv, ?_⟩
  intro a b
  have hresponse : ∀ e : Fin N → ℝ,
      HasDerivAt (stationaryAverageAbundance hN G hG a b e g hg)
        (∑ k : Fin d, sigmaCoefficients hN G g hg k * (a k.val - b (d - 1 - k.val))) 0 := by
    intro e
    rw [response_as_sigma hN hd G hG g hg a b]
    exact stationary_response hN G hG a b e g hg hg_diff
  refine ⟨hresponse, ?_, ?_⟩
  · intro hpositive e
    obtain ⟨ε, hε, hbound⟩ := positive_derivative _ _ (hresponse e) hpositive
    refine ⟨ε, hε, fun β hβ hβε => ?_⟩
    have hb := hbound β hβ hβε
    rwa [stationary_abundance_zero hN G hG a b e g hg] at hb
  · intro e E
    rw [(hresponse e).deriv, (hresponse (fun _ => E)).deriv]

end WantedExt.Biology.AspirationIndependentSigmaRuleWanted

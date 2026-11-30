/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import MathlibExt.Combinatorics.Additive.Basis
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.NumberTheory.Pell

/-!
# Quadratic recurrence sets as additive bases

For `α = √2`, the natural numbers `n ≥ 2` whose `α n²` is at distance strictly less than
`1 / log n` from an integer do not form an asymptotic additive basis of order two. Odd Pell
denominators obstruct representations by two large summands, and for each fixed small summand
its complementary phase converges to a nonzero point of the unit circle.

## References

* Jakub Konieczny, *Sets of recurrence as bases for the positive integers*, Acta Arithmetica
  174 (2016), 309–338, Lemmas 1.1 and 1.2 and Proposition 1.3 (the case of a tolerance tending
  to zero). <https://doi.org/10.4064/aa8125-4-2016>
* T. F. Bloom, *Erdős Problems*, Problem 1147. <https://www.erdosproblems.com/1147>
* The same Pell-denominator argument (the $1/8$ error bound, the $3/8$ phase separation, the
  $3/16$ cutoff and the fixed-summand limit) appears in the prior Lean proof in
  `plby/lean-proofs`, `src/latest/ErdosProblems/Erdos1147.lean`, lines 297–507, at commit
  `8822f7ddef30fadbd92e1c6ab4ed897af356af5e`.
  <https://github.com/plby/lean-proofs/blob/8822f7ddef30fadbd92e1c6ab4ed897af356af5e/src/latest/ErdosProblems/Erdos1147.lean#L297-L507>
-/

namespace MathlibExt.NumberTheory.QuadraticRecurrenceAdditiveBasisErdosProblem1147Wanted

@[expose] public section

/-- `{n ≥ 2 : ‖α n²‖ < 1 / log n}`, where `‖y‖ = |y - round y|` is the distance from `y` to the
nearest integer (`n = 1` is excluded since `1 / log 1` is undefined). -/
def quadraticRecurrenceSet (α : ℝ) : Set ℕ :=
  {n | 2 ≤ n ∧ |α * n ^ 2 - round (α * n ^ 2)| < 1 / Real.log n}

/-- Erdős Problem 1147: for every irrational `α > 0` the set is an asymptotic additive basis of
order `2` (every sufficiently large integer is the sum of two of its elements). -/
def quadraticRecurrenceSetIsBasisOfOrderTwo : Prop :=
  ∀ α : ℝ, 0 < α → Irrational α → (quadraticRecurrenceSet α).IsAsymptoticAddBasisOfOrder 2

end

open Filter Topology
open scoped Pointwise

-- Multiplying by (17, 6), the square of (3, 1), preserves odd coordinates.
private def pell : ℕ → Pell.Solution₁ 8
  | 0 => Pell.Solution₁.mk 3 1 (by norm_num)
  | i + 1 => Pell.Solution₁.mk 17 6 (by norm_num) * pell i

private theorem pell_spec (i : ℕ) :
    0 < (pell i).x ∧ (i : ℤ) < (pell i).y ∧ Odd (pell i).x ∧ Odd (pell i).y := by
  induction i with
  | zero => norm_num [pell, Int.odd_iff]
  | succ i ih =>
    rcases ih with ⟨hx, hy, hxo, hyo⟩
    simp only [pell, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul, Pell.Solution₁.x_mk,
      Pell.Solution₁.y_mk, Nat.cast_succ, Int.odd_iff] at *
    omega

private def pellDenominator (i : ℕ) : ℕ := (pell i).y.toNat

private theorem pellDenominator_cast (i : ℕ) : (pellDenominator i : ℤ) = (pell i).y :=
  Int.toNat_of_nonneg (by have := (pell_spec i).2.1; omega)

private theorem lt_pellDenominator (i : ℕ) : i < pellDenominator i := by
  exact_mod_cast (pellDenominator_cast i).symm ▸ (pell_spec i).2.1

private theorem tendsto_pellDenominator : Tendsto pellDenominator atTop atTop :=
  tendsto_atTop_mono (fun i => (lt_pellDenominator i).le) tendsto_id

-- The approximation to `√2 * N` by `p / 2` is from above.
private noncomputable def pellError (i : ℕ) : ℝ := (pell i).x / 2 - √2 * pellDenominator i

private theorem pellError_mul (i : ℕ) :
    pellError i * (√2 * pellDenominator i + (pell i).x / 2) = 1 / 4 := by
  have h : (pell i).x ^ 2 - (8 : ℤ) * (pellDenominator i : ℤ) ^ 2 = 1 := by
    rw [pellDenominator_cast]
    exact (pell i).prop
  have hr : ((pell i).x : ℝ) ^ 2 - 8 * (pellDenominator i : ℝ) ^ 2 = 1 := by exact_mod_cast h
  calc
    _ = ((pell i).x / 2 : ℝ) ^ 2 - (√2) ^ 2 * (pellDenominator i : ℝ) ^ 2 := by
      unfold pellError
      ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num)]; linarith

private theorem pell_sum_pos (i : ℕ) : 0 < √2 * (pellDenominator i : ℝ) + (pell i).x / 2 := by
  have hx : (0 : ℝ) < (pell i).x := by exact_mod_cast (pell_spec i).1
  positivity

private theorem pellError_pos (i : ℕ) : 0 < pellError i := by
  apply pos_of_mul_pos_left ?_ (pell_sum_pos i).le
  rw [pellError_mul]
  norm_num

private theorem pellDenominator_mul_error_lt (i : ℕ) :
    (pellDenominator i : ℝ) * pellError i < 1 / 8 := by
  have hN : (0 : ℝ) < pellDenominator i := by
    exact_mod_cast (Nat.zero_le i).trans_lt (lt_pellDenominator i)
  have hα : 1 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have he := pellError_pos i
  have hD : 2 * (pellDenominator i : ℝ) < √2 * pellDenominator i + (pell i).x / 2 := by
    unfold pellError at he
    linarith [mul_lt_mul_of_pos_right hα hN]
  nlinarith only [mul_lt_mul_of_pos_right hD he, pellError_mul i]

private theorem tendsto_pellError : Tendsto pellError atTop (𝓝 0) := by
  have hN : Tendsto (fun i => (pellDenominator i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_pellDenominator
  have hD : Tendsto (fun i => √2 * (pellDenominator i : ℝ) + (pell i).x / 2) atTop atTop := by
    refine tendsto_atTop_mono (fun i => ?_) hN
    have hx : (0 : ℝ) < (pell i).x := by exact_mod_cast (pell_spec i).1
    have hα : 1 < √2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (Nat.cast_nonneg _) hα.le) (by positivity)
  have he : ∀ i, pellError i = (1 / 4 : ℝ) * (√2 * pellDenominator i + (pell i).x / 2)⁻¹ := by
    intro i
    rw [← div_eq_mul_inv, eq_div_iff (pell_sum_pos i).ne', pellError_mul]
  simpa only [Function.comp_apply, ← he, mul_zero] using
    (tendsto_inv_atTop_zero.comp hD).const_mul (1 / 4 : ℝ)

private theorem tendsto_pellDenominator_mul_error :
    Tendsto (fun i => (pellDenominator i : ℝ) * pellError i) atTop (𝓝 (√2 / 16)) := by
  have hα : (√2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hd : (2 * √2 : ℝ) ≠ 0 := by positivity
  have he : ∀ i, (pellDenominator i : ℝ) * pellError i = (1 / 4 - pellError i ^ 2) / (2 * √2) := by
    intro i
    apply (eq_div_iff hd).2
    calc
      _ = pellError i * (√2 * pellDenominator i + (pell i).x / 2) - pellError i ^ 2 := by
        unfold pellError
        ring
      _ = _ := by rw [pellError_mul]
  have hlim : (1 / 4 - 0 ^ 2 : ℝ) / (2 * √2) = √2 / 16 := by
    apply (div_eq_iff hd).2
    nlinarith only [hα]
  simpa only [← he, hlim] using
    ((tendsto_const_nhds (x := (1 / 4 : ℝ))).sub (tendsto_pellError.pow 2)).div_const (2 * √2)

private noncomputable def quadraticPhase (n : ℕ) : UnitAddCircle := ↑(√2 * (n : ℝ) ^ 2)

private theorem norm_quadraticPhase_lt {n : ℕ} (hn : n ∈ quadraticRecurrenceSet √2) :
    ‖quadraticPhase n‖ < 1 / Real.log n := by
  rw [quadraticPhase, UnitAddCircle.norm_eq]
  exact hn.2

-- If `a + b = N`, the rational part of the difference is `(N * p) / 2 - b * p`.
private theorem phase_sub {i a b : ℕ} (h : a + b = pellDenominator i) :
    quadraticPhase a - quadraticPhase b =
      ↑((1 / 2 : ℝ) - ((a : ℝ) - b) * pellError i) := by
  obtain ⟨k, hk⟩ := (pell_spec i).2.2.2.mul (pell_spec i).2.2.1
  have hcast : (pellDenominator i : ℝ) * (pell i).x = 2 * (k : ℝ) + 1 := by
    rw [← pellDenominator_cast i] at hk
    exact_mod_cast hk
  have hsum : (a : ℝ) + b = pellDenominator i := by exact_mod_cast h
  have hreal : √2 * (a : ℝ) ^ 2 - √2 * (b : ℝ) ^ 2 =
      ((k - (b : ℤ) * (pell i).x : ℤ) : ℝ) + (1 / 2 - ((a : ℝ) - b) * pellError i) := by
    calc
      _ = ((a : ℝ) - b) * (√2 * pellDenominator i) := by rw [← hsum]; ring
      _ = (pellDenominator i : ℝ) * (pell i).x / 2 - b * ((pell i).x : ℝ) -
          ((a : ℝ) - b) * pellError i := by unfold pellError; rw [← hsum]; ring
      _ = _ := by rw [hcast]; push_cast; ring
  have hz : (↑(((k - (b : ℤ) * (pell i).x : ℤ) : ℝ)) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨k - (b : ℤ) * (pell i).x, by simp [zsmul_eq_mul]⟩
  unfold quadraticPhase
  rw [← AddCircle.coe_sub, hreal, AddCircle.coe_add, hz, zero_add]

private theorem phase_sub_norm_gt {i a b : ℕ} (h : a + b = pellDenominator i) :
    3 / 8 < ‖quadraticPhase a - quadraticPhase b‖ := by
  have hN : (a : ℝ) + b = pellDenominator i := by exact_mod_cast h
  have hab : |(a : ℝ) - b| ≤ pellDenominator i := by
    rw [abs_le, ← hN]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  have he : |((a : ℝ) - b) * pellError i| < 1 / 8 := by
    rw [abs_mul, abs_of_pos (pellError_pos i)]
    exact (mul_le_mul_of_nonneg_right hab (pellError_pos i).le).trans_lt
      (pellDenominator_mul_error_lt i)
  have hhalf : ‖(↑(1 / 2 : ℝ) : UnitAddCircle)‖ = 1 / 2 := by
    simpa using AddCircle.norm_half_period_eq (p := (1 : ℝ))
  have he' : ‖(↑(((a : ℝ) - b) * pellError i) : UnitAddCircle)‖ =
      |((a : ℝ) - b) * pellError i| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr (by rw [abs_one]; linarith)
  have hbound := norm_le_norm_sub_add (↑(1 / 2 : ℝ) : UnitAddCircle)
    (↑(((a : ℝ) - b) * pellError i) : UnitAddCircle)
  rw [hhalf, ← AddCircle.coe_sub, ← phase_sub h, he'] at hbound
  linarith

private theorem tendsto_quadraticPhase_sub (a : ℕ) :
    Tendsto (fun i => quadraticPhase (pellDenominator i - a)) atTop
      (𝓝 (↑(1 / 2 + √2 * ((a : ℝ) ^ 2 - 1 / 16) : ℝ) : UnitAddCircle)) := by
  have hlim : Tendsto (fun i => 1 / 2 - ((pellDenominator i : ℝ) * pellError i -
      (2 * (a : ℝ)) * pellError i) + √2 * (a : ℝ) ^ 2) atTop
      (𝓝 (1 / 2 + √2 * ((a : ℝ) ^ 2 - 1 / 16))) := by
    have ht := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
      (tendsto_pellDenominator_mul_error.sub (tendsto_pellError.const_mul (2 * (a : ℝ))))
    convert ht.add_const (√2 * (a : ℝ) ^ 2) using 2
    ring
  refine ((AddCircle.continuous_mk' (1 : ℝ)).tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [tendsto_pellDenominator.eventually_ge_atTop a] with i hi
  have h := phase_sub (Nat.sub_add_cancel hi)
  have hcast : ((pellDenominator i - a : ℕ) : ℝ) = (pellDenominator i : ℝ) - a := Nat.cast_sub hi
  rw [hcast] at h
  rw [sub_eq_iff_eq_add.mp h]
  unfold quadraticPhase
  rw [← AddCircle.coe_add]
  apply congrArg (fun x : ℝ => (x : UnitAddCircle))
  ring

private theorem endpoint_limit_ne_zero (a : ℕ) :
    (↑(1 / 2 + √2 * ((a : ℝ) ^ 2 - 1 / 16) : ℝ) : UnitAddCircle) ≠ 0 := by
  have hq : (a : ℚ) ^ 2 - 1 / 16 ≠ 0 := by
    rcases Nat.eq_zero_or_pos a with ha | ha
    · simp [ha]
    · have ha' : (1 : ℚ) ≤ a := by exact_mod_cast ha
      nlinarith [sq_nonneg ((a : ℚ) - 1)]
  have hi := (irrational_sqrt_two.mul_ratCast hq).ratCast_add (1 / 2 : ℚ)
  push_cast at hi
  intro hz
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
  exact Irrational.ne_int hi k (by simpa [zsmul_eq_mul] using hk.symm)

private theorem tendsto_tolerance : Tendsto (fun n : ℕ => 1 / Real.log (n : ℝ)) atTop (𝓝 0) := by
  simp only [one_div]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem eventually_complement_not_mem (a : ℕ) :
    ∀ᶠ i in atTop, pellDenominator i - a ∉ quadraticRecurrenceSet √2 := by
  have hsub : Tendsto (fun i => pellDenominator i - a) atTop atTop := by
    refine tendsto_atTop.2 fun b => (tendsto_pellDenominator.eventually_ge_atTop (b + a)).mono ?_
    intro i hi
    omega
  have hε := tendsto_tolerance.comp hsub
  have hphase := (tendsto_quadraticPhase_sub a).norm
  have hpos := norm_pos_iff.mpr (endpoint_limit_ne_zero a)
  have he := hε.eventually_lt_const (half_pos hpos)
  have hp := hphase.eventually_const_lt (half_lt_self hpos)
  filter_upwards [he, hp] with i he hp hi
  exact (hp.trans (norm_quadraticPhase_lt hi)).not_gt he

/--
Resolved false: Konieczny proved that `A` is not an additive basis of order `2` for `α = √2` and for
almost every `α > 0` (indeed for every `ε(n) → 0` in place of `1 / log n`, for almost every `α`);
erdosproblems.com/1147 lists the problem as disproved. Source: T. F. Bloom, Erdős Problems, Problem
#1147, https://www.erdosproblems.com/1147 (status DISPROVED (LEAN)); resolution: J. Konieczny, Sets
of recurrence as bases for the positive integers, Acta Arith. (2016), 309-338,
erdosproblems.com/1147: false for almost every α > 0 and for α = √2; formal proof plby/lean-proofs
src/latest/ErdosProblems/Erdos1147.lean.
-/
public theorem quadraticRecurrenceSetIsBasisOfOrderTwo_refuted :
    ¬ quadraticRecurrenceSetIsBasisOfOrderTwo := by
  intro h
  have hbasis := h (√2) (by positivity) irrational_sqrt_two
  rw [Set.IsAsymptoticAddBasisOfOrder, Nat.cofinite_eq_atTop, two_nsmul] at hbasis
  obtain ⟨K, hK⟩ := eventually_atTop.mp
    (tendsto_tolerance.eventually_lt_const (by norm_num : (0 : ℝ) < 3 / 16))
  have hsmall : ∀ᶠ i in atTop, ∀ a : Fin K, pellDenominator i - (a : ℕ) ∉
      quadraticRecurrenceSet √2 :=
    eventually_all.mpr fun a => eventually_complement_not_mem a
  have hnone : ∀ᶠ i in atTop, pellDenominator i ∉
      quadraticRecurrenceSet √2 + quadraticRecurrenceSet √2 := by
    filter_upwards [hsmall] with i hi hmem
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hmem
    by_cases haK : a < K
    · exact hi ⟨a, haK⟩ (by rwa [← hab, Nat.add_sub_cancel_left])
    by_cases hbK : b < K
    · exact hi ⟨b, hbK⟩ (by rwa [← hab, Nat.add_sub_cancel_right])
    have ha' := (norm_quadraticPhase_lt ha).trans (hK a (le_of_not_gt haK))
    have hb' := (norm_quadraticPhase_lt hb).trans (hK b (le_of_not_gt hbK))
    linarith [phase_sub_norm_gt hab, norm_sub_le (quadraticPhase a) (quadraticPhase b)]
  exact (hnone.and (tendsto_pellDenominator.eventually hbasis)).exists.elim fun _ hi => hi.1 hi.2

end MathlibExt.NumberTheory.QuadraticRecurrenceAdditiveBasisErdosProblem1147Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.CriticalTrianglePoisson
import Mathlib.Tactic

/-! # Four-vertex triangle counts and planting -/

noncomputable section
open Finset MeasureTheory Filter
open MathlibExt.Combinatorics.RandomGraphTrianglePoisson
open MathlibExt.Combinatorics.RandomGraphTriangleThreshold
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Probability.Combinatorics.RandomSubset
open scoped _root_.unitInterval Topology NNReal
namespace MathlibExtTest.CriticalTrianglePoisson

-- Use decidable finite edge checks for an independent enumeration of all 64 graphs.
private def hasEdges (T : Triple 4) (w : Pair 4 → Bool) : Bool :=
  decide (∀ e ∈ pairsIn T.val, w e = true)
private def score (w : Pair 4 → Bool) := (univ.filter fun T : Triple 4 ↦ hasEdges T w).card
private lemma actual (w : Pair 4 → Bool) : triangleCount w = score w := by
  classical
  unfold score triangleCount
  calc _ = ∑ T : Triple 4, if hasEdges T w then 1 else 0 := by
         apply sum_congr rfl; intro T _
         simp [triangle, containsEvent, hasEdges]
       _ = _ := by simp
private def base : Triple 4 := ⟨{0, 1, 2}, by decide⟩
private def patched (w : Pair 4 → Bool) (e : Pair 4) : Bool :=
  if e.val ⊆ base.val then true else w e
private lemma actual_plant (w : Pair 4 → Bool) : plant base w = patched w := by
  funext e; simp [plant, patched, pairsIn]
private lemma frequencies : (univ.filter (fun w : Pair 4 → Bool ↦ score w = 0)).card = 41 ∧
    (univ.filter (fun w : Pair 4 → Bool ↦ score w = 1)).card = 16 ∧
    (univ.filter (fun w : Pair 4 → Bool ↦ score w = 2)).card = 6 ∧
    (univ.filter (fun w : Pair 4 → Bool ↦ score w = 3)).card = 0 ∧
    (univ.filter (fun w : Pair 4 → Bool ↦ score w = 4)).card = 1 := by decide +kernel
private lemma mismatch :
    (univ.filter fun w : Pair 4 → Bool ↦ score (patched w) ≠ score w + 1).card = 27 := by decide +kernel

private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev μ := randomSubsetLaw (fun _ : Pair 4 ↦ half)
private lemma probability (P : (Pair 4 → Bool) → Prop) [DecidablePred P] :
    μ.real {w | P w} = ((univ.filter P).card : ℝ) / 64 := by
  have atom (w : Pair 4 → Bool) : μ.real {w} = 1 / 64 := by
    rw [randomSubsetLaw_real_singleton]
    have eq (i : Pair 4) : (if w i then (half : ℝ) else 1 - half) = 1 / 2 := by
      cases w i <;> norm_num [half]
    simp only [eq, prod_const, card_univ, Fintype.card_finset_len, Fintype.card_fin]
    norm_num [Nat.choose]
  rw [show {w | P w} = (↑(univ.filter P) : Set (Pair 4 → Bool)) by ext; simp,
    ← sum_measureReal_singleton]
  simp [atom, div_eq_mul_inv]

-- Exact finite probabilities, neither Poisson nor independent Bernoulli triangles.
example : μ.real {w | triangleCount w = 0} = 41 / 64 ∧ μ.real {w | triangleCount w = 3} = 0 ∧
    μ.real {w | triangleCount (plant base w) ≠ triangleCount w + 1} = 27 / 64 := by
  simp_rw [actual, actual_plant]
  rw [probability, probability, probability, frequencies.1, frequencies.2.2.2.1, mismatch]
  norm_num

-- At limiting mean 1/6, the valid sequence p_n=1/(n+1)
-- has limiting triangle-free probability exp(-1/6).
private def sparse (n : ℕ) : I := ⟨1 / ((n : ℝ) + 1), by positivity, by
  apply (div_le_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
example : Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ sparse n)).real
    {w | (pairGraph w).CliqueFree 3}) atTop (𝓝 (Real.exp (-(1 / 6 : ℝ)))) := by
  have lim : Tendsto (fun n : ℕ ↦ (n : ℝ) * sparse n) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ)) (f := atTop)).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [sub_zero] at h; apply h.congr; intro n; dsimp [sparse]; field_simp; ring
  simpa using critical_void sparse (c := 1) one_pos lim

end MathlibExtTest.CriticalTrianglePoisson

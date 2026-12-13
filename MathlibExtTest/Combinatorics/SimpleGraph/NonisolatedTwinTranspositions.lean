/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.NonisolatedTwinTranspositions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Positive-degree twins on four vertices -/

noncomputable section
open Finset MeasureTheory Filter Topology unitInterval
open MathlibExt.Combinatorics.RamseyErdosLowerBound
open MathlibExt.Combinatorics.NonisolatedTwinTranspositions
open MathlibExt.Probability.Combinatorics.RandomSubset
namespace MathlibExtTest.NonisolatedTwinTranspositions

private abbrev Ω := Pair 4 → Bool
private def half : I := ⟨1 / 2, by norm_num, by norm_num⟩
private abbrev μ := randomSubsetLaw fun _ : Pair 4 ↦ half
private def g (w : Ω) := pairGraph w
private instance (w : Ω) : DecidableRel (g w).Adj := fun x y ↦
  if h : x = y then isFalse (fun ⟨ne, _⟩ ↦ ne h) else
    if b : w ⟨{x, y}, card_pair h⟩ = true then isTrue ⟨h, b⟩
    else isFalse (fun ⟨_, on⟩ ↦ b on)
private def X (w : Ω) := (swaps (g w)).card
private def Y (w : Ω) := cherries (g w)
private def Z (w : Ω) := (centers (g w)).card
private def bits (s : Finset (Pair 4)) (i : Pair 4) := decide (i ∈ s)
private def layer (f : Ω → ℕ) (k : ℕ) :=
  (univ : Finset (Pair 4)).powerset.filter fun s ↦ f (bits s) = k
private def freq (f : Ω → ℕ) (k : ℕ) := (layer f k).card

-- A complete graph has six eligible transpositions but no pendant pair. The
-- empty graph also has six transpositions as automorphisms, none eligible.
example : X (fun _ ↦ true) = 6 ∧ Y (fun _ ↦ true) = 0 ∧ X (fun _ ↦ false) = 0 := by decide +kernel
-- A three-leaf star contributes three pendant pairs but only one center.
private def star (i : Pair 4) := decide ((0 : Fin 4) ∈ i.val)
example : X star = 3 ∧ Y star = 3 ∧ Z star = 1 := by decide +kernel

private lemma counts : Fintype.card Ω = 64 ∧ freq X 0 = 13 ∧ freq X 1 = 30 ∧
    freq X 2 = 12 ∧ freq X 3 = 8 ∧ freq X 6 = 1 ∧
    freq Y 0 = 48 ∧ freq Y 1 = 12 ∧ freq Y 3 = 4 := by decide +kernel
private lemma atom (w : Ω) : μ.real {w} = 1 / 64 := by
  rw [randomSubsetLaw_real_singleton]
  have bit (i) : (if w i then (half : ℝ) else 1 - half) = 1 / 2 := by cases w i <;> norm_num [half]
  simp only [bit, prod_const, card_univ, Fintype.card_finset_len, Fintype.card_fin]
  norm_num [Nat.choose]
private lemma prob (f : Ω → ℕ) (k : ℕ) : μ.real {w | f w = k} = freq f k / (64 : ℝ) := by
  classical
  have eq : {w : Ω | f w = k} = (↑((layer f k).image bits) : Set _) := by
    ext w; constructor
    · intro h; let S := univ.filter fun i ↦ w i = true
      have e : bits S = w := by funext i; cases v : w i <;> simp [bits, S, v]
      exact mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), e ▸ h⟩, e⟩
    · intro h; obtain ⟨S, hs, rfl⟩ := mem_image.mp h; exact (mem_filter.mp hs).2
  have inj : Function.Injective bits := by
    intro S T h; ext i; simpa [bits] using congrFun h i
  rw [eq, ← sum_measureReal_singleton]
  simp [atom, freq, card_image_of_injective _ inj, div_eq_mul_inv]

example : μ.real {w | X w = 0} = 13 / 64 ∧ μ.real {w | Y w = 0} = 3 / 4 := by
  obtain ⟨_, x, _, _, _, _, y, _, _⟩ := counts
  rw [prob, prob, x, y]; norm_num
open scoped Classical in
example : (∫ w : Ω, ((swaps (pairGraph w)).card : ℝ) ∂μ) = 21 / 16 ∧
    (∫ w : Ω, (cherries (pairGraph w) : ℝ) ∂μ) = 3 / 8 := by
  have a := swap_mean 4 half; have b := cherry_mean 4 (by decide) half
  norm_num [half, Nat.choose] at a b; exact ⟨a, b⟩

-- The events do not coincide at finite n. Test the high-probability reduction
-- against all possible graphs, not only its two individual means.
example : ((univ : Finset (Pair 4)).powerset.filter fun S ↦
    X (bits S) = Y (bits S) ∧ Y (bits S) = Z (bits S)).card = 25 := by decide +kernel

-- Instantiate the zero-offset upper window with actual unit-interval parameters.
example : ∃ p : ℕ → I, Tendsto (fun n ↦ (randomSubsetLaw (fun _ : Pair n ↦ p n)).real
    {w | @swaps n (pairGraph w) (Classical.decRel _) = ∅}) atTop (𝓝 (Real.exp (-(1 / 8)))) := by
  let v (n : ℕ) := (Real.log n + 2 * Real.log (Real.log n)) / (2 * n)
  let p (n : ℕ) := Set.projIcc 0 1 zero_le_one (v n)
  have L : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have r : Tendsto (fun n : ℕ ↦ Real.log (Real.log n) / Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp L
  have d : Tendsto (fun n : ℕ ↦ Real.log n / n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have z : Tendsto v atTop (𝓝 0) := by
    have h := (((r.const_mul 2).add (tendsto_const_nhds (x := (1 : ℝ)))).mul d).div_const 2
    norm_num at h; apply h.congr'
    filter_upwards [L.eventually_gt_atTop 1, eventually_gt_atTop 0] with n hl hn
    dsimp [v]; field_simp [(zero_lt_one.trans hl).ne']; ring
  have h : Tendsto (fun n : ℕ ↦ 2*n*(p n : ℝ)-Real.log n-2*Real.log (Real.log n)) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [z.eventually_lt_const zero_lt_one, L.eventually_gt_atTop 1,
      eventually_gt_atTop 0] with n h hl hn
    have nn : 0 ≤ v n := div_nonneg (by linarith [Real.log_nonneg hl.le]) (by positivity)
    have eq : (p n : ℝ) = v n := congrArg Subtype.val (Set.projIcc_of_mem zero_le_one ⟨nn, h.le⟩)
    rw [eq]; unfold v; field_simp; ring
  refine ⟨p, ?_⟩; simpa using void_limit p 0 h

end MathlibExtTest.NonisolatedTwinTranspositions

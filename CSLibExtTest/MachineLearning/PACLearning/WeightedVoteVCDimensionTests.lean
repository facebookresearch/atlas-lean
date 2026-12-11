/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.PACLearning.WeightedVoteVCDimension
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! # Weighted vote VC dimension tests

Consumer checks for the weighted-vote growth comparison and VC bound: a
concrete eight-hypothesis family on `Fin 3 → ℝ` with VC dimension three
(shattering the standard unit vectors), both theorems applied to it at
`T = d = 3`, sign/tie/negative-weight checks of the vote encoding, the
homogeneous-vs-affine distinction, and a one-dimensional contrast family
outside the `d ≥ 3` regime.
-/

@[expose] public section

open Cslib.MachineLearning.PACLearning

namespace CSLibExtTest.MachineLearning.PACLearning

/-- Standard unit vectors in `Fin 3 → ℝ`. -/
def e : Fin 3 → (Fin 3 → ℝ) := fun j i => if i = j then 1 else 0

/-- Coordinate threshold predicates `x j > 1 / 2`. -/
noncomputable def p (j : Fin 3) : (Fin 3 → ℝ) → Bool := fun x => decide (1 / 2 < x j)

/-- The fourth predicate, `x 0 > 2` (false on all unit vectors). -/
noncomputable def q : (Fin 3 → ℝ) → Bool := fun x => decide (2 < x 0)

/-- Reversals of the coordinate predicates. -/
noncomputable def pRev (j : Fin 3) : (Fin 3 → ℝ) → Bool := fun x => !(p j x)

/-- Reversal of the fourth predicate. -/
noncomputable def qRev : (Fin 3 → ℝ) → Bool := fun x => !(q x)

open Classical in
/-- The eight-hypothesis base family, as a finite set. -/
noncomputable def stumpH : Finset ((Fin 3 → ℝ) → Bool) :=
  {p 0, p 1, p 2, q, pRev 0, pRev 1, pRev 2, qRev}

open Classical in
/-- The eight-hypothesis base family, as a concept class. -/
noncomputable def stumpB : ConceptClass (Fin 3 → ℝ) Bool := ↑stumpH

open Classical in
/-- The three-point sample of unit vectors. -/
noncomputable def s3 : Finset (Fin 3 → ℝ) := {e 0, e 1, e 2}

/-- Coordinate predicates detect the matching unit vector. -/
theorem p_at (j k : Fin 3) : p j (e k) = decide (j = k) := by
  simp only [p, e]
  by_cases h : j = k
  · subst h
    simp only [ite_true, decide_true, decide_eq_true_eq]
    norm_num
  · simp only [h, ite_false, decide_false, decide_eq_false_iff_not]
    norm_num

/-- The fourth predicate is false on every unit vector. -/
theorem q_at (k : Fin 3) : q (e k) = false := by
  simp only [q, e]
  by_cases h : (0 : Fin 3) = k
  · subst h
    simp only [ite_true, decide_eq_false_iff_not]
    norm_num
  · simp only [h, ite_false, decide_eq_false_iff_not]
    norm_num

/-- Reversals negate the coordinate predicates on unit vectors. -/
theorem pRev_at (j k : Fin 3) : pRev j (e k) = !(decide (j = k)) := by
  simp only [pRev, p_at]

/-- The fourth reversal is true on every unit vector. -/
theorem qRev_at (k : Fin 3) : qRev (e k) = true := by
  simp only [qRev, q_at, Bool.not_false]

/-- A coordinate predicate holds at its own unit vector. -/
theorem p_true (j : Fin 3) : p j (e j) = true := by
  simp [p_at]

/-- A coordinate predicate fails at other unit vectors. -/
theorem p_false {j k : Fin 3} (h : j ≠ k) : p j (e k) = false := by
  simp [p_at, h]

/-- A reversal holds at other unit vectors. -/
theorem pRev_true {j k : Fin 3} (h : j ≠ k) : pRev j (e k) = true := by
  simp [pRev_at, h]

/-- A reversal fails at its own unit vector. -/
theorem pRev_false (j : Fin 3) : pRev j (e j) = false := by
  simp [pRev_at]

/-- Distinct indices give distinct unit vectors. -/
private theorem e_ne_of_ne {i j : Fin 3} (h : i ≠ j) : e i ≠ e j := by
  intro hcon
  have h0 := congrFun hcon i
  simp only [e] at h0
  simp [h] at h0

/-- The sample has three points. -/
theorem s3_card : s3.card = 3 := by
  have h01 : e 0 ≠ e 1 := e_ne_of_ne (by decide)
  have h02 : e 0 ≠ e 2 := e_ne_of_ne (by decide)
  have h12 : e 1 ≠ e 2 := e_ne_of_ne (by decide)
  simp only [s3]
  rw [Finset.card_insert_of_notMem (by simp [h01, h02]),
    Finset.card_insert_of_notMem (by simp [h12]), Finset.card_singleton]

/-- The base family shatters the three unit vectors. -/
theorem stumpB_shatters : SetShatters stumpB ↑s3 := by
  intro W' hW'
  have hmem : ∀ y ∈ W', y = e 0 ∨ y = e 1 ∨ y = e 2 := by
    intro y hy
    have h := hW' hy
    simpa [s3] using h
  have hx3 : ∀ x : Fin 3 → ℝ, x ∈ (↑s3 : Set (Fin 3 → ℝ)) → x = e 0 ∨ x = e 1 ∨ x = e 2 := by
    intro x hx
    simpa [s3] using hx
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n10 : (1 : Fin 3) ≠ 0 := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have n20 : (2 : Fin 3) ≠ 0 := by decide
  have n21 : (2 : Fin 3) ≠ 1 := by decide
  have m0 : e 0 ∈ (↑s3 : Set (Fin 3 → ℝ)) := by simp [s3]
  have m1 : e 1 ∈ (↑s3 : Set (Fin 3 → ℝ)) := by simp [s3]
  have m2 : e 2 ∈ (↑s3 : Set (Fin 3 → ℝ)) := by simp [s3]
  rcases Classical.em ((e 0) ∈ W') with h0 | h0 <;>
    rcases Classical.em ((e 1) ∈ W') with h1 | h1 <;>
      rcases Classical.em ((e 2) ∈ W') with h2 | h2
  · refine ⟨qRev, by simp [stumpB, stumpH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxmem⟩
      rcases hx3 x hxmem with rfl | rfl | rfl
      · exact h0
      · exact h1
      · exact h2
    · intro hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact ⟨qRev_at 0, m0⟩
      · exact ⟨qRev_at 1, m1⟩
      · exact ⟨qRev_at 2, m2⟩
  · refine ⟨pRev 2, by simp [stumpB, stumpH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxmem⟩
      rcases hx3 x hxmem with rfl | rfl | rfl
      · exact h0
      · exact h1
      · rw [pRev_false 2] at hx
        simp at hx
    · intro hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact ⟨pRev_true n20, m0⟩
      · exact ⟨pRev_true n21, m1⟩
      · exact absurd hx h2
  · refine ⟨pRev 1, by simp [stumpB, stumpH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxmem⟩
      rcases hx3 x hxmem with rfl | rfl | rfl
      · exact h0
      · rw [pRev_false 1] at hx
        simp at hx
      · exact h2
    · intro hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact ⟨pRev_true n10, m0⟩
      · exact absurd hx h1
      · exact ⟨pRev_true n12, m2⟩
  · refine ⟨p 0, by simp [stumpB, stumpH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxmem⟩
      rcases hx3 x hxmem with rfl | rfl | rfl
      · exact h0
      · rw [p_false n01] at hx
        simp at hx
      · rw [p_false n02] at hx
        simp at hx
    · intro hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact ⟨p_true 0, m0⟩
      · exact absurd hx h1
      · exact absurd hx h2
  · refine ⟨pRev 0, by simp [stumpB, stumpH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxmem⟩
      rcases hx3 x hxmem with rfl | rfl | rfl
      · rw [pRev_false 0] at hx
        simp at hx
      · exact h1
      · exact h2
    · intro hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact absurd hx h0
      · exact ⟨pRev_true n01, m1⟩
      · exact ⟨pRev_true n02, m2⟩
  · refine ⟨p 1, by simp [stumpB, stumpH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxmem⟩
      rcases hx3 x hxmem with rfl | rfl | rfl
      · rw [p_false n10] at hx
        simp at hx
      · exact h1
      · rw [p_false n12] at hx
        simp at hx
    · intro hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact absurd hx h0
      · exact ⟨p_true 1, m1⟩
      · exact absurd hx h2
  · refine ⟨p 2, by simp [stumpB, stumpH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxmem⟩
      rcases hx3 x hxmem with rfl | rfl | rfl
      · rw [p_false n20] at hx
        simp at hx
      · rw [p_false n21] at hx
        simp at hx
      · exact h2
    · intro hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
      · exact ⟨p_true 2, m2⟩
  · refine ⟨q, by simp [stumpB, stumpH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hxmem⟩
      rcases hx3 x hxmem with rfl | rfl | rfl
      · rw [q_at 0] at hx
        simp at hx
      · rw [q_at 1] at hx
        simp at hx
      · rw [q_at 2] at hx
        simp at hx
    · intro hx
      rcases hmem x hx with rfl | rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
      · exact absurd hx h2

/-- A finite class realizes `2 ^ W.card ≤ H.card` on shattered `W`
(adapted from the native finite-class argument). -/
private theorem two_pow_card_le_of_shatters_fin {α : Type*} (H : Finset (α → Bool))
    (W : Finset α) (hWshat : SetShatters (↑H : ConceptClass α Bool) (↑W)) :
    2 ^ W.card ≤ H.card := by
  have hreal : ∀ t : Finset ↥W, ∃ c : α → Bool,
      c ∈ (↑H : ConceptClass α Bool) ∧ ∀ w : ↥W, (c ↑w = true ↔ w ∈ t) := by
    intro t
    have hTsub : (fun w : ↥W => (w : α)) '' (↑t : Set ↥W) ⊆ (↑W : Set α) := by
      rintro x ⟨w, -, rfl⟩
      exact w.2
    obtain ⟨c, hcC, hcT⟩ := hWshat _ hTsub
    refine ⟨c, hcC, fun w => ?_⟩
    have hwW : (w : α) ∈ (↑W : Set α) := w.2
    have hiff : ((w : α) ∈ c ⁻¹' {true} ∩ ↑W) ↔
        (w : α) ∈ (fun w : ↥W => (w : α)) '' ↑t := by rw [hcT]
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_image, Finset.mem_coe] at hiff
    constructor
    · intro htrue
      obtain ⟨w', hw't, hcoe⟩ := hiff.mp ⟨htrue, hwW⟩
      have heq : w' = w := Subtype.ext_iff.mpr hcoe
      subst heq
      exact hw't
    · intro hwt
      exact (hiff.mpr ⟨w, hwt, rfl⟩).1
  obtain ⟨f, hf⟩ := Classical.skolem.mp hreal
  have hfinj : Function.Injective f := by
    intro t₁ t₂ hft
    ext w
    rw [← (hf t₁).2 w, ← (hf t₂).2 w, hft]
  have hmemH : ∀ t, f t ∈ H := by
    intro t
    have hc : f t ∈ (↑H : ConceptClass α Bool) := (hf t).1
    exact Finset.mem_coe.mp hc
  have hginj : Function.Injective (fun t : Finset ↥W => (⟨f t, hmemH t⟩ : ↥H)) := by
    intro t₁ t₂ hgt
    have hft : f t₁ = f t₂ := congrArg Subtype.val hgt
    exact hfinj hft
  have hcard := Fintype.card_le_of_injective _ hginj
  rw [Fintype.card_finset, Fintype.card_coe, Fintype.card_coe] at hcard
  exact hcard

/-- The eight-member family has at most eight members. -/
theorem stumpH_card_le : stumpH.card ≤ 8 := by
  classical
  have h1 : ({qRev} : Finset ((Fin 3 → ℝ) → Bool)).card ≤ 1 := by simp
  have h2 : ({pRev 2, qRev} : Finset ((Fin 3 → ℝ) → Bool)).card ≤ 2 :=
    le_trans (Finset.card_insert_le _ _) (by omega)
  have h3 : ({pRev 1, pRev 2, qRev} : Finset ((Fin 3 → ℝ) → Bool)).card ≤ 3 :=
    le_trans (Finset.card_insert_le _ _) (by omega)
  have h4 : ({pRev 0, pRev 1, pRev 2, qRev} : Finset ((Fin 3 → ℝ) → Bool)).card ≤ 4 :=
    le_trans (Finset.card_insert_le _ _) (by omega)
  have h5 : ({q, pRev 0, pRev 1, pRev 2, qRev} : Finset ((Fin 3 → ℝ) → Bool)).card ≤ 5 :=
    le_trans (Finset.card_insert_le _ _) (by omega)
  have h6 : ({p 2, q, pRev 0, pRev 1, pRev 2, qRev} :
      Finset ((Fin 3 → ℝ) → Bool)).card ≤ 6 :=
    le_trans (Finset.card_insert_le _ _) (by omega)
  have h7 : ({p 1, p 2, q, pRev 0, pRev 1, pRev 2, qRev} :
      Finset ((Fin 3 → ℝ) → Bool)).card ≤ 7 :=
    le_trans (Finset.card_insert_le _ _) (by omega)
  have h8 : ({p 0, p 1, p 2, q, pRev 0, pRev 1, pRev 2, qRev} :
      Finset ((Fin 3 → ℝ) → Bool)).card ≤ 8 :=
    le_trans (Finset.card_insert_le _ _) (by omega)
  simpa [stumpH] using h8

/-- The base family has finite VC dimension. -/
theorem stumpB_finite : HasFiniteVCDim stumpB := by
  apply hasFiniteVCDim_iff.mpr
  refine ⟨3, fun W hW => ?_⟩
  have hW' : SetShatters (↑stumpH : ConceptClass (Fin 3 → ℝ) Bool) ↑W := hW
  have h2 := two_pow_card_le_of_shatters_fin stumpH W hW'
  have h3 : 2 ^ W.card ≤ 2 ^ 3 := by
    calc 2 ^ W.card ≤ stumpH.card := h2
      _ ≤ 8 := stumpH_card_le
      _ = 2 ^ 3 := by norm_num
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3

/-- The base family has VC dimension three. -/
theorem stumpB_vcDim : vcDim stumpB = 3 := by
  have hle : vcDim stumpB ≤ 3 := by
    have hH : stumpH.Nonempty := ⟨p 0, by simp [stumpH]⟩
    have hL := vcDim_le_log_two_card stumpH stumpB rfl hH
    have h3 : 2 ^ vcDim stumpB ≤ 2 ^ 3 := by
      calc 2 ^ vcDim stumpB ≤ stumpH.card := hL
        _ ≤ 8 := stumpH_card_le
        _ = 2 ^ 3 := by norm_num
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h3
  have hge : 3 ≤ vcDim stumpB := by
    have h3mem : 3 ∈ {n : ℕ | ∃ W : Finset (Fin 3 → ℝ),
      W.card = n ∧ SetShatters stumpB (↑W)} :=
      ⟨s3, s3_card, stumpB_shatters⟩
    unfold vcDim
    exact le_csSup stumpB_finite h3mem
  exact le_antisymm hle hge

/-- The base growth function at three is eight. -/
theorem growthFunction_stumpB_3 : growthFunction stumpB 3 = 8 := by
  have hle : growthFunction stumpB 3 ≤ 8 := by
    have h := growthFunction_le_two_pow stumpB 3
    norm_num at h
    exact h
  have hge : 8 ≤ growthFunction stumpB 3 := by
    have hcard : (traceFamily stumpB s3).card = 8 := by
      have h := setShatters_iff_card_traceFamily.mp stumpB_shatters
      rw [s3_card] at h
      norm_num at h
      exact h
    have hle2 := traceFamily_card_le_growthFunction stumpB s3
    rw [s3_card, hcard] at hle2
    exact hle2
  exact le_antisymm hle hge

/-- Growth comparison applied at `T = 3`, `m = 3`. The coefficient
`512 = 8 ^ 3` is the directly derived value, not an optimality claim. -/
theorem votes_growth3_le : growthFunction (weightedVoteClass stumpB 3) 3 ≤
    512 * growthFunction (homogeneousHalfspaceClass 3) 3 := by
  have h := growthFunction_weightedVote_le stumpB 3 3 le_rfl
  rw [growthFunction_stumpB_3] at h
  norm_num at h
  exact h

/-- Votes over the base family have finite VC dimension. -/
theorem votes_finite : HasFiniteVCDim (weightedVoteClass stumpB 3) :=
  (vcDim_weightedVote_le stumpB 3 3 stumpB_finite stumpB_vcDim le_rfl le_rfl).1

/-- VC bound applied at `d = T = 3`. -/
theorem votes_bound : (vcDim (weightedVoteClass stumpB 3) : ℝ) ≤
    12 * (3 * Real.log 12 + 2) := by
  have h := (vcDim_weightedVote_le stumpB 3 3 stumpB_finite stumpB_vcDim le_rfl le_rfl).2
  norm_num at h ⊢
  exact h

/-- Test-local signed scorer: the exact vote sum for weights `w` and
voters `h` at point `x`, definitionally the body summed by
`weightedVoteClass`. -/
noncomputable def voteScore {α : Type*} {T : ℕ} (w : Fin T → ℝ)
    (h : Fin T → α → Bool) (x : α) : ℝ :=
  ∑ t, w t * (if h t x then (1 : ℝ) else (-1))

/-- Test-local unsigned scorer: the same voters and weights with `0/1`
encoding, for contrast with the signed rule. -/
noncomputable def voteScore01 {α : Type*} {T : ℕ} (w : Fin T → ℝ)
    (h : Fin T → α → Bool) (x : α) : ℝ :=
  ∑ t, w t * (if h t x then (1 : ℝ) else 0)

/-- A classifier built from the signed scorer lies in the vote class. -/
theorem mem_weightedVoteClass_of_score {α : Type*} {B : ConceptClass α Bool}
    {T : ℕ} (w : Fin T → ℝ) (h : Fin T → α → Bool)
    (hmem : ∀ t, h t ∈ B) :
    (fun x => decide (0 < voteScore w h x)) ∈ weightedVoteClass B T :=
  ⟨w, h, hmem, rfl⟩

/-- Positive unit weight on stump `p 0` scores `1` at `e 0`. -/
theorem score_single_pos :
    voteScore (fun _ : Fin 1 => (1 : ℝ)) (fun _ => p 0) (e 0) = 1 := by
  change (∑ t : Fin 1, (1 : ℝ) * (if p 0 (e 0) then (1 : ℝ) else (-1))) = 1
  rw [Fin.sum_univ_one, p_true 0]
  norm_num

/-- The fixed positive single voter lies in the vote class. -/
theorem mem_single_pos :
    (fun x => decide (0 < voteScore (fun _ : Fin 1 => (1 : ℝ)) (fun _ => p 0) x)) ∈
      weightedVoteClass stumpB 1 :=
  mem_weightedVoteClass_of_score _ _ (fun _ => by simp [stumpB, stumpH])

/-- The fixed positive single voter predicts `true` at `e 0`. -/
theorem pred_single_pos :
    (fun x => decide (0 < voteScore (fun _ : Fin 1 => (1 : ℝ)) (fun _ => p 0) x))
      (e 0) = true := by
  change decide (0 < voteScore (fun _ : Fin 1 => (1 : ℝ)) (fun _ => p 0) (e 0)) = true
  rw [score_single_pos]
  norm_num [decide_eq_true_eq]

/-- Reversing the fixed positive prediction is false. -/
theorem pred_single_pos_ne :
    ¬ (fun x => decide (0 < voteScore (fun _ : Fin 1 => (1 : ℝ)) (fun _ => p 0) x))
      (e 0) = false := by
  simp [pred_single_pos]

/-- Negative unit weight on the same stump scores `-1` at `e 0`. -/
theorem score_single_neg :
    voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 0) (e 0) = -1 := by
  change (∑ t : Fin 1, (-1 : ℝ) * (if p 0 (e 0) then (1 : ℝ) else (-1))) = -1
  rw [Fin.sum_univ_one, p_true 0]
  norm_num

/-- The fixed negative single voter lies in the vote class. -/
theorem mem_single_neg :
    (fun x => decide (0 < voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 0) x)) ∈
      weightedVoteClass stumpB 1 :=
  mem_weightedVoteClass_of_score _ _ (fun _ => by simp [stumpB, stumpH])

/-- The fixed negative single voter predicts `false` at `e 0`. -/
theorem pred_single_neg :
    (fun x => decide (0 < voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 0) x))
      (e 0) = false := by
  change decide (0 < voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 0) (e 0)) = false
  rw [score_single_neg]
  norm_num [decide_eq_false_iff_not]

/-- Reversing the fixed negative prediction is false. -/
theorem pred_single_neg_ne :
    ¬ (fun x => decide (0 < voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 0) x))
      (e 0) = true := by
  simp [pred_single_neg]

/-- Repeated voters with cancelling weights score exactly zero. -/
theorem score_cancel : voteScore ![1, -1] ![p 0, p 0] (e 0) = 0 := by
  change (∑ t : Fin 2, ![1, -1] t *
    (if ![p 0, p 0] t (e 0) then (1 : ℝ) else (-1))) = 0
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p_true 0]
  norm_num

/-- The fixed cancelling vote lies in the vote class. -/
theorem mem_cancel :
    (fun x => decide (0 < voteScore ![1, -1] ![p 0, p 0] x)) ∈
      weightedVoteClass stumpB 2 :=
  mem_weightedVoteClass_of_score _ _ (fun t => by fin_cases t <;> simp [stumpB, stumpH])

/-- The zero score predicts `false`: the threshold is strict. -/
theorem pred_cancel :
    (fun x => decide (0 < voteScore ![1, -1] ![p 0, p 0] x)) (e 0) = false := by
  change decide (0 < voteScore ![1, -1] ![p 0, p 0] (e 0)) = false
  rw [score_cancel]
  norm_num [decide_eq_false_iff_not]

/-- Reversing the fixed tie prediction is false. -/
theorem pred_cancel_ne :
    ¬ (fun x => decide (0 < voteScore ![1, -1] ![p 0, p 0] x)) (e 0) = true := by
  simp [pred_cancel]

/-- A weak threshold would call the tie `true`; the vote rule does not. -/
theorem pred_cancel_weak :
    decide (0 ≤ voteScore ![1, -1] ![p 0, p 0] (e 0)) = true := by
  rw [score_cancel]
  norm_num [decide_eq_true_eq]

/-- The split vote scores zero under the signed encoding. -/
theorem score_split_signed : voteScore ![1, 1] ![p 0, pRev 0] (e 0) = 0 := by
  change (∑ t : Fin 2, ![1, 1] t *
    (if ![p 0, pRev 0] t (e 0) then (1 : ℝ) else (-1))) = 0
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p_true 0, pRev_false 0]
  norm_num

/-- The fixed split vote lies in the vote class. -/
theorem mem_split :
    (fun x => decide (0 < voteScore ![1, 1] ![p 0, pRev 0] x)) ∈
      weightedVoteClass stumpB 2 :=
  mem_weightedVoteClass_of_score _ _ (fun t => by fin_cases t <;> simp [stumpB, stumpH])

/-- The signed split vote predicts `false` at `e 0`. -/
theorem pred_split_signed :
    (fun x => decide (0 < voteScore ![1, 1] ![p 0, pRev 0] x)) (e 0) = false := by
  change decide (0 < voteScore ![1, 1] ![p 0, pRev 0] (e 0)) = false
  rw [score_split_signed]
  norm_num [decide_eq_false_iff_not]

/-- Reversing the fixed signed split prediction is false. -/
theorem pred_split_signed_ne :
    ¬ (fun x => decide (0 < voteScore ![1, 1] ![p 0, pRev 0] x)) (e 0) = true := by
  simp [pred_split_signed]

/-- The same fixed vote scores one under the `0/1` encoding. -/
theorem score_split_01 : voteScore01 ![1, 1] ![p 0, pRev 0] (e 0) = 1 := by
  change (∑ t : Fin 2, ![1, 1] t *
    (if ![p 0, pRev 0] t (e 0) then (1 : ℝ) else 0)) = 1
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, p_true 0, pRev_false 0]
  norm_num

/-- Under `0/1` scoring the same vote predicts `true`: opposite of signed. -/
theorem pred_split_01 :
    decide (0 < voteScore01 ![1, 1] ![p 0, pRev 0] (e 0)) = true := by
  rw [score_split_01]
  norm_num [decide_eq_true_eq]

/-- Reversing the fixed `0/1` split prediction is false. -/
theorem pred_split_01_ne :
    ¬ decide (0 < voteScore01 ![1, 1] ![p 0, pRev 0] (e 0)) = false := by
  simp [pred_split_01]

/-- Stump `p 1` is nonconstant: true at `e 1`. -/
theorem p1_nonconst_true : p 1 (e 1) = true := p_true 1

/-- Stump `p 1` is nonconstant: false at `e 0`. -/
theorem p1_nonconst_false : p 1 (e 0) = false := p_false (by decide)

/-- A negative weight on the false point scores `1`. -/
theorem score_singleton_neg :
    voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 1) (e 0) = 1 := by
  change (∑ t : Fin 1, (-1 : ℝ) * (if p 1 (e 0) then (1 : ℝ) else (-1))) = 1
  rw [Fin.sum_univ_one, p1_nonconst_false]
  norm_num

/-- The fixed negative-weight singleton vote lies in the vote class. -/
theorem mem_singleton_neg :
    (fun x => decide (0 < voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 1) x)) ∈
      weightedVoteClass stumpB 1 :=
  mem_weightedVoteClass_of_score _ _ (fun _ => by simp [stumpB, stumpH])

/-- The negative-weight singleton vote predicts `true` at `e 0`. -/
theorem pred_singleton_neg :
    (fun x => decide (0 < voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 1) x))
      (e 0) = true := by
  change decide (0 < voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 1) (e 0)) = true
  rw [score_singleton_neg]
  norm_num [decide_eq_true_eq]

/-- Reversing the fixed singleton prediction is false. -/
theorem pred_singleton_neg_ne :
    ¬ (fun x => decide (0 < voteScore (fun _ : Fin 1 => (-1 : ℝ)) (fun _ => p 1) x))
      (e 0) = false := by
  simp [pred_singleton_neg]

/-- No `0/1` vote on this singleton realizes `true` at `e 0`, at any weight. -/
theorem pred_singleton_01_none (w : ℝ) :
    decide (0 < voteScore01 (fun _ : Fin 1 => w) (fun _ => p 1) (e 0)) = false := by
  have h0 : voteScore01 (fun _ : Fin 1 => w) (fun _ => p 1) (e 0) = 0 := by
    change (∑ t : Fin 1, w * (if p 1 (e 0) then (1 : ℝ) else 0)) = 0
    rw [Fin.sum_univ_one, p1_nonconst_false]
    norm_num
  rw [h0]
  norm_num [decide_eq_false_iff_not]

/-- The `0/1` impossibility is sharp at every weight. -/
theorem pred_singleton_01_none_ne (w : ℝ) :
    ¬ decide (0 < voteScore01 (fun _ : Fin 1 => w) (fun _ => p 1) (e 0)) = true := by
  simp [pred_singleton_01_none w]

/-- No nonnegative-weight signed vote on this singleton realizes `true`. -/
theorem pred_singleton_nonneg_none (w : ℝ) (hw : 0 ≤ w) :
    decide (0 < voteScore (fun _ : Fin 1 => w) (fun _ => p 1) (e 0)) = false := by
  have h0 : voteScore (fun _ : Fin 1 => w) (fun _ => p 1) (e 0) = -w := by
    change (∑ t : Fin 1, w * (if p 1 (e 0) then (1 : ℝ) else (-1))) = -w
    rw [Fin.sum_univ_one, p1_nonconst_false]
    norm_num
  rw [h0, decide_eq_false_iff_not]
  intro hlt
  linarith

/-- The nonnegative-weight impossibility is sharp at every weight. -/
theorem pred_singleton_nonneg_none_ne (w : ℝ) (hw : 0 ≤ w) :
    ¬ decide (0 < voteScore (fun _ : Fin 1 => w) (fun _ => p 1) (e 0)) = true := by
  simp [pred_singleton_nonneg_none w hw]

/-- One homogeneous classifier cannot label both `v` and `-v` positive:
there is no bias term. -/
theorem homog_not_both {T : ℕ} (c : (Fin T → ℝ) → Bool)
    (hc : c ∈ homogeneousHalfspaceClass T) (v : Fin T → ℝ) :
    ¬(c v = true ∧ c (-v) = true) := by
  obtain ⟨w, rfl⟩ := hc
  rintro ⟨h1, h2⟩
  simp only [decide_eq_true_eq, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib] at h1 h2
  linarith

/-- The two constant hypotheses on `Fin 1`, as a finite set. -/
def constH : Finset ((Fin 1) → Bool) :=
  {fun _ : Fin 1 => false, fun _ : Fin 1 => true}

/-- A one-dimensional contrast family: the two constants on `Fin 1`.
Its VC dimension is one, outside the `d ≥ 3` regime. -/
noncomputable def constB : ConceptClass (Fin 1) Bool := ↑constH

/-- The constant family has two members. -/
theorem constH_card : constH.card = 2 := by
  have hne : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro h
    have hx := congrFun h 0
    simp at hx
  simp only [constH]
  exact Finset.card_pair hne

/-- The two constants shatter the singleton. -/
theorem constB_singleton : SetShatters constB ({0} : Set (Fin 1)) := by
  intro W' hW'
  rw [Set.subset_singleton_iff] at hW'
  rcases Classical.em ((0 : Fin 1) ∈ W') with h | h
  · refine ⟨fun _ => true, by simp [constB, constH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨-, rfl⟩
      exact h
    · intro hx
      rw [hW' x hx]
      exact ⟨trivial, rfl⟩
  · refine ⟨fun _ => false, by simp [constB, constH], ?_⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hlt, rfl⟩
      simp at hlt
    · intro hx
      rw [hW' x hx] at hx
      exact absurd hx h

/-- The contrast family has finite VC dimension. -/
theorem constB_finite : HasFiniteVCDim constB := by
  apply hasFiniteVCDim_iff.mpr
  refine ⟨1, fun W hW => ?_⟩
  have hW' : SetShatters (↑constH : ConceptClass (Fin 1) Bool) ↑W := hW
  have h2 := two_pow_card_le_of_shatters_fin constH W hW'
  have h1 : 2 ^ W.card ≤ 2 ^ 1 := by
    calc 2 ^ W.card ≤ constH.card := h2
      _ = 2 := constH_card
      _ = 2 ^ 1 := by norm_num
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1

/-- The contrast family has VC dimension one. -/
theorem constB_vcDim : vcDim constB = 1 := by
  have hle : vcDim constB ≤ 1 := by
    have hH : constH.Nonempty := ⟨fun _ : Fin 1 => false, by simp [constH]⟩
    have hL := vcDim_le_log_two_card constH constB rfl hH
    have h1 : 2 ^ vcDim constB ≤ 2 ^ 1 := by
      calc 2 ^ vcDim constB ≤ constH.card := hL
        _ = 2 := constH_card
        _ = 2 ^ 1 := by norm_num
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h1
  have hge : 1 ≤ vcDim constB := by
    have h1mem : 1 ∈ {n : ℕ | ∃ W : Finset (Fin 1),
      W.card = n ∧ SetShatters constB (↑W)} := by
      refine ⟨{0}, Finset.card_singleton 0, ?_⟩
      rw [Finset.coe_singleton]
      exact constB_singleton
    unfold vcDim
    exact le_csSup constB_finite h1mem
  exact le_antisymm hle hge

/-- Growth comparison applies with no dimension hypothesis. -/
theorem constB_growth2_le : growthFunction (weightedVoteClass constB 3) 2 ≤
    (growthFunction constB 2) ^ 3 * growthFunction (homogeneousHalfspaceClass 3) 2 :=
  growthFunction_weightedVote_le constB 3 2 le_rfl

/-- On the finite domain `Fin 1` there is no `2`-sample, so growth is zero. -/
theorem growthFunction_constB_2 : growthFunction constB 2 = 0 := by
  unfold growthFunction
  have hempty : { (traceFamily constB s).card | (s : Finset (Fin 1)) (_ : s.card = 2) } = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, rfl⟩
    have hle := Finset.card_le_univ s
    rw [Fintype.card_fin] at hle
    omega
  rw [hempty]
  exact csSup_empty

/-- Votes on the finite domain inherit the zero growth at `m = 2`. -/
theorem votes_constB_growth2_eq : growthFunction (weightedVoteClass constB 3) 2 = 0 := by
  have h := constB_growth2_le
  rw [growthFunction_constB_2] at h
  simp at h
  omega

end CSLibExtTest.MachineLearning.PACLearning

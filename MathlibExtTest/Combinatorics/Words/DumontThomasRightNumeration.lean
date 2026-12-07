/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Order.Filter.AtTopBot.Basic
import MathlibExt.Combinatorics.Words.DumontThomasRightNumeration

namespace MetaMathlibExt.dumontThomas_numeration.Tests

private def letterImage (_ : Bool) : List Bool := [false, true]

private def alternating (i : ℕ) : Bool := i % 2 == 1

private theorem alternating_fixed (n i : ℕ)
    (hi : i < (morphExtend letterImage ((List.range n).map alternating)).length) :
    (morphExtend letterImage ((List.range n).map alternating))[i] = alternating i := by
  have hrep (w : List Bool) : morphExtend letterImage w =
      (List.replicate w.length [false, true]).flatten := by
    induction w with
    | nil => exact morphExtend_nil letterImage
    | cons a w ih =>
      rw [show a :: w = [a] ++ w by rfl, morphExtend_append, morphExtend_singleton, ih]
      simp [letterImage, List.replicate_succ]
  have himage : morphExtend letterImage ((List.range n).map alternating) =
      (List.replicate n [false, true]).flatten := by
    simpa only [List.length_map, List.length_range] using hrep ((List.range n).map alternating)
  have hlookup (m j : ℕ) (hj : j < (List.replicate m [false, true]).flatten.length) :
      (List.replicate m [false, true]).flatten[j]? = some (alternating j) := by
    induction m generalizing j with
    | zero => simp at hj
    | succ m ih =>
      simp only [List.replicate_succ, List.flatten_cons] at hj ⊢
      by_cases h : 2 ≤ j
      · have hj' : j - 2 < (List.replicate m [false, true]).flatten.length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hj
          omega
        rw [List.getElem?_append_right h]
        change (List.replicate m [false, true]).flatten[j - 2]? = some (alternating j)
        rw [ih _ hj']
        have hmod : (j - 2) % 2 = j % 2 := by omega
        simp only [alternating, hmod]
      · have hj' : j = 0 ∨ j = 1 := by omega
        rcases hj' with rfl | rfl <;> rfl
  have h : (morphExtend letterImage ((List.range n).map alternating))[i]? =
      some (alternating i) := by
    rw [himage]
    exact hlookup n i (by simpa only [← himage] using hi)
  exact (List.getElem?_eq_some_iff.mp h).2

private theorem grows : Filter.Tendsto (fun k => (morphIterate letterImage k [false]).length)
    Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => ?_⟩
  rw [morphIterate_length_of_uniform (fun _ => rfl : ∀ b, (letterImage b).length = 2)]
  simpa only [List.length_singleton, Nat.mul_one] using hk.trans Nat.lt_two_pow_self.le

private theorem isSubstitution : IsSubstitution letterImage :=
  IsSubstitution.of_nonempty_images (fun _ => by simp [letterImage]) grows

private def path (tail : List Bool × Bool) : ℕ → List Bool × Bool
  | 0 => tail
  | _ + 1 => ([false], true)

private theorem path_admissible (tail : List Bool × Bool)
    (h : tail.1 ++ [tail.2] <+: letterImage true) :
    IsLetterAdmissibleSequence letterImage false (path tail) 1 := by
  apply IsLetterAdmissibleSequence.of_top_prefix
  · apply IsAdmissibleSequence.of_prefixes
    intro i hi
    obtain rfl : i = 0 := by omega
    exact h
  · exact ⟨[], rfl⟩

private theorem path_word (tail : List Bool × Bool) :
    ((List.range 2).reverse.map fun j => morphIterate letterImage j (path tail j).1).flatten =
      [false, true] ++ tail.1 := by
  change morphIterate letterImage 1 [false] ++ (morphIterate letterImage 0 tail.1 ++ []) = _
  rw [morphIterate_succ_right, morphExtend_singleton]
  simp only [morphIterate_zero, List.append_nil, letterImage]

-- At the length of the first seed iterate, the unique expansion skips that entire block.
example : ∃ (k : ℕ) (s : ℕ → List Bool × Bool),
    IsLetterAdmissibleSequence letterImage false s k ∧ k = 1 ∧
      s 1 = ([false], true) ∧ s 0 = ([], false) := by
  obtain ⟨k, s, hs, huniq⟩ :=
    dumontThomas_numeration letterImage isSubstitution false alternating alternating_fixed
      rfl grows 2 (by decide)
  obtain ⟨rfl, heq⟩ := huniq 1 (path ([], false))
    ⟨path_admissible _ (by decide), by decide, by rw [path_word]; decide⟩
  exact ⟨1, s, hs.1, rfl, (heq 1 (by decide)).symm, (heq 0 (by decide)).symm⟩

-- At length three the smaller word contributes as well, after the larger block.
example : ∃ (k : ℕ) (s : ℕ → List Bool × Bool),
    IsLetterAdmissibleSequence letterImage false s k ∧ k = 1 ∧
      s 1 = ([false], true) ∧ s 0 = ([false], true) := by
  obtain ⟨k, s, hs, huniq⟩ :=
    dumontThomas_numeration letterImage isSubstitution false alternating alternating_fixed
      rfl grows 3 (by decide)
  obtain ⟨rfl, heq⟩ := huniq 1 (path ([false], true))
    ⟨path_admissible _ (by decide), by decide, by rw [path_word]; decide⟩
  exact ⟨1, s, hs.1, rfl, (heq 1 (by decide)).symm, (heq 0 (by decide)).symm⟩

-- Compute the Fibonacci prefix 01 of 010, its two admissible pairs, and their emissions.
example (η : Bool → List Bool) (h₀ : η false = [false, true]) (h₁ : η true = [false]) :
    [false, true] <+: morphIterate η 2 [false] ∧
      [false, true].length < (morphIterate η 2 [false]).length ∧
      IsLetterAdmissibleSequence η false (path ([], false)) 1 ∧
      (∑ j ∈ Finset.range 2, (morphIterate η j (path ([], false) j).1).length) = 2 ∧
      ((List.range 2).reverse.map fun j => morphIterate η j (path ([], false) j).1).flatten =
        [false, true] := by
  have hfirst : morphIterate η 1 [false] = [false, true] := by
    rw [morphIterate_succ_right, morphExtend_singleton, morphIterate_zero, h₀]
  have hsecond : morphIterate η 2 [false] = [false, true, false] := by
    rw [morphIterate_succ, hfirst]
    change morphExtend η ([false] ++ [true]) = _
    rw [morphExtend_append, morphExtend_singleton, morphExtend_singleton, h₀, h₁]
    rfl
  have hadm : IsLetterAdmissibleSequence η false (path ([], false)) 1 := by
    apply IsLetterAdmissibleSequence.of_top_prefix
    · apply IsAdmissibleSequence.of_prefixes
      intro i hi
      obtain rfl : i = 0 := by omega
      change [false] <+: η true
      rw [h₁]
    · change [false, true] <+: η false
      rw [h₀]
  rw [hsecond]
  refine ⟨⟨[false], rfl⟩, by decide, hadm, ?_, ?_⟩
  · rw [Finset.sum_range_succ, Finset.sum_range_one]
    change (morphIterate η 0 []).length + (morphIterate η 1 [false]).length = 2
    rw [morphIterate_zero, hfirst]
    rfl
  · change morphIterate η 1 [false] ++ (morphIterate η 0 [] ++ []) = _
    rw [hfirst, morphIterate_zero]
    rfl

-- Enumerate every depth-two path from 0 in the Fibonacci substitution, using the two prefix
-- tests directly. The paths, listed top pair first, have distinct weights 0, 1, and 2.
example (η : Bool → List Bool) (h₀ : η false = [false, true]) (h₁ : η true = [false]) :
    let paths : List ((List Bool × Bool) × (List Bool × Bool)) :=
      [(([], false), ([], false)), (([], false), ([false], true)), (([false], true), ([], false))]
    (∀ top bottom : List Bool × Bool,
      (top.1 ++ [top.2] <+: η false ∧ bottom.1 ++ [bottom.2] <+: η top.2) ↔
        (top, bottom) ∈ paths) ∧
    (∀ s : ℕ → List Bool × Bool, (s 1, s 0) ∈ paths →
      IsLetterAdmissibleSequence η false s 1) ∧
    paths.map (fun (top, bottom) =>
      (morphIterate η 1 top.1).length + (morphIterate η 0 bottom.1).length) = [0, 1, 2] := by
  have prefix01 (m : List Bool) (a : Bool) :
      m ++ [a] <+: [false, true] ↔ (m, a) = ([], false) ∨ (m, a) = ([false], true) := by
    rcases m with _ | ⟨b, _ | ⟨c, m⟩⟩ <;> simp [List.cons_prefix_cons]
  have prefix0 (m : List Bool) (a : Bool) :
      m ++ [a] <+: [false] ↔ (m, a) = ([], false) := by
    cases m <;> simp [List.cons_prefix_cons]
  intro paths
  have enumerate (top bottom : List Bool × Bool) :
      (top.1 ++ [top.2] <+: η false ∧ bottom.1 ++ [bottom.2] <+: η top.2) ↔
        (top, bottom) ∈ paths := by
    change _ ↔ (top, bottom) ∈
      [(([], false), ([], false)), (([], false), ([false], true)), (([false], true), ([], false))]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨ht, hb⟩
      rcases (prefix01 top.1 top.2).mp (h₀ ▸ ht) with ht | ht
      · rw [Prod.eta] at ht
        subst top
        rcases (prefix01 bottom.1 bottom.2).mp (h₀ ▸ hb) with hb | hb
        · exact Or.inl ⟨rfl, (Prod.eta bottom).symm.trans hb⟩
        · exact Or.inr (Or.inl ⟨rfl, (Prod.eta bottom).symm.trans hb⟩)
      · rw [Prod.eta] at ht
        subst top
        exact Or.inr (Or.inr ⟨rfl, (Prod.eta bottom).symm.trans
          ((prefix0 bottom.1 bottom.2).mp (h₁ ▸ hb))⟩)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp [h₀, h₁, List.cons_prefix_cons]
  refine ⟨enumerate, ?_, ?_⟩
  · intro s hs
    obtain ⟨ht, hb⟩ := (enumerate (s 1) (s 0)).mpr hs
    apply IsLetterAdmissibleSequence.of_top_prefix _ ht
    apply IsAdmissibleSequence.of_prefixes
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hb
  · change [(morphIterate η 1 []).length + (morphIterate η 0 []).length,
      (morphIterate η 1 []).length + (morphIterate η 0 [false]).length,
      (morphIterate η 1 [false]).length + (morphIterate η 0 []).length] = [0, 1, 2]
    simp only [morphIterate_succ, morphIterate_zero, morphExtend_nil, morphExtend_singleton, h₀]
    rfl

-- The public uniqueness clause recovers the two chosen pairs for the uniform substitution.
example : ∃ s : ℕ → List Bool × Bool, IsLetterAdmissibleSequence letterImage false s 1 ∧
    s 0 = ([], false) ∧ s 1 = ([false], true) := by
  have hfirst : morphIterate letterImage 1 [false] = [false, true] := by
    rw [morphIterate_succ_right, morphExtend_singleton, morphIterate_zero]
    rfl
  have hsecond : morphIterate letterImage 2 [false] = [false, true, false, true] := by
    rw [morphIterate_succ, hfirst]
    change morphExtend letterImage ([false] ++ [true]) = _
    rw [morphExtend_append, morphExtend_singleton, morphExtend_singleton]
    rfl
  obtain ⟨s, hs, huniq, _⟩ := existsUnique_letterAdmissibleSequence_of_properPrefix
    letterImage isSubstitution 2 (by decide) [false, true] false
    (by rw [hsecond]; exact ⟨[false, true], rfl⟩) (by rw [hsecond]; decide)
  have hweight : [false, true].length =
      ∑ j ∈ Finset.range 2, (morphIterate letterImage j (path ([], false) j).1).length := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    change 2 = (morphIterate letterImage 0 []).length + (morphIterate letterImage 1 [false]).length
    rw [morphIterate_zero, hfirst]
    rfl
  have he := huniq _ (path_admissible _ (by decide)) hweight
  exact ⟨s, hs.1, (he 0 (by decide)).symm, (he 1 (by decide)).symm⟩

end MetaMathlibExt.dumontThomas_numeration.Tests

namespace MetaMathlibExt.dumontThomas_numeration_rightPeriodic.Tests

private def phaseSwap (b : Bool) : List Bool := [!b, !b]

attribute [local irreducible] morphExtend morphIterate IsSubstitution
  IsAdmissibleSequence IsLetterAdmissibleSequence

private theorem swapTwice : morphIterate phaseSwap 2 [false] = [false, false, false, false] := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, morphIterate_succ_right, morphExtend_singleton,
    show (1 : ℕ) = 0 + 1 by rfl, morphIterate_succ_right, morphIterate_zero]
  change morphExtend phaseSwap ([true] ++ [true]) = _
  rw [morphExtend_append]
  simp [morphExtend_singleton, phaseSwap]

private theorem phase_nil (k : ℕ) : morphIterate phaseSwap k [] = [] := by
  induction k with
  | zero => exact morphIterate_zero phaseSwap _
  | succ k ih => rw [morphIterate_succ, ih, morphExtend_nil]

-- The first letter changes at one step, so the two-step fixture is not a fixed point.
example : morphIterate phaseSwap 1 [false] ≠ [false, false] := by
  rw [show (1 : ℕ) = 0 + 1 by rfl, morphIterate_succ_right, morphIterate_zero,
    morphExtend_singleton]
  decide

private theorem grows : Filter.Tendsto (fun k => (morphIterate phaseSwap k [false]).length)
    Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun m => ⟨m, fun k hk => ?_⟩
  have htwo : ∀ b, (phaseSwap b).length = 2 := fun _ => rfl
  rw [morphIterate_length_of_uniform htwo]
  simpa only [List.length_singleton, Nat.mul_one] using hk.trans Nat.lt_two_pow_self.le

private theorem twoPeriodic (n i : ℕ)
    (hi : i < (morphIterate phaseSwap 2 ((List.range n).map fun _ => false)).length) :
    (morphIterate phaseSwap 2 ((List.range n).map fun _ => false))[i] = false := by
  have h (m : ℕ) : ∀ b ∈ morphIterate phaseSwap 2 (List.replicate m false), b = false := by
    induction m with
    | zero => simp [phase_nil]
    | succ m ih =>
      rw [List.replicate_succ, show false :: List.replicate m false =
        [false] ++ List.replicate m false by rfl, morphIterate_append, swapTwice]
      intro b hb
      rcases List.mem_append.mp hb with hl | hr
      · simpa using hl
      · exact ih b hr
  have he : ((List.range n).map fun _ => false) = List.replicate n false := by simp
  apply h n
  rw [← he]
  exact List.getElem_mem hi

private theorem substitution : IsSubstitution phaseSwap :=
  IsSubstitution.of_nonempty_images (fun _ => by simp [phaseSwap]) grows

private def periodPath : ℕ → List Bool × Bool
  | 0 => ([false], false)
  | _ + 1 => ([], true)

private theorem periodPath_admissible :
    IsLetterAdmissibleSequence phaseSwap false periodPath 1 := by
  apply IsLetterAdmissibleSequence.of_top_prefix
  · apply IsAdmissibleSequence.of_prefixes
    intro i hi
    obtain rfl : i = 0 := by omega
    exact ⟨[], rfl⟩
  · exact ⟨[true], rfl⟩

-- The leading single word is empty but the top period is not. The normalized depth is 2.
example : ∃ k s, IsLetterAdmissibleSequence phaseSwap false s (k - 1) ∧
    k = 2 ∧ s 1 = ([], true) ∧ s 0 = ([false], false) := by
  obtain ⟨k, s, hs, hu⟩ :=
    dumontThomas_numeration_rightPeriodic phaseSwap substitution false grows (fun _ => false)
      rfl 2 (by decide) twoPeriodic 1 (by decide)
  have hrep : (List.range 1).map (fun _ => false) =
      ((List.range 2).reverse.map fun j => morphIterate phaseSwap j (periodPath j).1).flatten := by
    change [false] = morphIterate phaseSwap 1 [] ++ (morphIterate phaseSwap 0 [false] ++ [])
    rw [phase_nil, morphIterate_zero, List.nil_append, List.append_nil]
  obtain ⟨rfl, he⟩ := hu 2 periodPath ⟨dvd_rfl, periodPath_admissible, by decide, hrep⟩
  exact ⟨2, s, hs.2.1, rfl, (he 1 (by decide)).symm, (he 0 (by decide)).symm⟩

end MetaMathlibExt.dumontThomas_numeration_rightPeriodic.Tests

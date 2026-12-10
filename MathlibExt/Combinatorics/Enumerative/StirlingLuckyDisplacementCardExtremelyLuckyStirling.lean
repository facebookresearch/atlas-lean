/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fintype.Fin
public import Mathlib.Combinatorics.Enumerative.DyckWord

/-!
# Counting extremely lucky Stirling permutations

For positive order `n`, the extremely lucky Stirling permutations are counted by `catalan n`.
The proof constructs a bijection with Dyck words by marking first and second occurrences.
The inverse nests and concatenates words using the first-return decomposition of a Dyck word.

## References

L. Colmenarejo, A. Dawkins, J. Elder, P. E. Harris, K. J. Harry,
S. Kara, D. Smith, and B. E. Tenner, *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7
(arXiv:2403.03280).
-/

namespace MetaMathlibExt

@[expose] public section


private def firstIndex {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) : Fin (2 * n) :=
  (Finset.univ.filter (fun j => w j = w i)).min' ⟨i, by simp⟩
private theorem firstIndex_letter {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) :
    w (firstIndex w i) = w i := by
  exact (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter (fun j => w j = w i)) ⟨i, by simp⟩)).2
private theorem firstIndex_le {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) :
    firstIndex w i ≤ i := Finset.min'_le _ _ (by simp)
private theorem firstIndex_first {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) :
    ¬ ∃ j < firstIndex w i, w j = w (firstIndex w i) := by
  rintro ⟨j, hj, he⟩
  have hmem : j ∈ Finset.univ.filter (fun k => w k = w i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact he.trans (firstIndex_letter w i)
  exact (not_lt_of_ge (Finset.min'_le _ j hmem)) hj
private theorem occurrence_pair {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) {v : ℕ} (hv : v ∈ Finset.Icc 1 n) :
    ∃ a b : Fin (2 * n), a < b ∧
      ∀ i, w i = v ↔ i = a ∨ i = b := by
  obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp (hw.2.1 v hv)
  have hm (i : Fin (2 * n)) : w i = v ↔ i = a ∨ i = b := by
    have := congrArg (fun s : Finset (Fin (2 * n)) => i ∈ s) he
    simpa using this
  rcases lt_or_gt_of_ne hab with h | h
  · exact ⟨a, b, h, hm⟩
  · exact ⟨b, a, h, fun i => (hm i).trans or_comm⟩
private theorem second_letter_injective {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) {i j : Fin (2 * n)}
    (hi : ∃ k < i, w k = w i) (hj : ∃ k < j, w k = w j) (he : w i = w j) : i = j := by
  obtain ⟨a, b, hab, hp⟩ := occurrence_pair hw (hw.1 i)
  have ib : i = b := by
    rcases (hp i).mp rfl with h | h
    · exfalso
      obtain ⟨k, hk, he⟩ := hi
      rcases (hp k).mp he with rfl | rfl <;> subst i <;> exact (not_lt_of_ge (by omega)) hk
    · exact h
  have jb : j = b := by
    rcases (hp j).mp he.symm with h | h
    · exfalso
      obtain ⟨k, hk, hk'⟩ := hj
      rcases (hp k).mp (hk'.trans he.symm) with rfl | rfl <;>
        subst j <;> exact (not_lt_of_ge (by omega)) hk
    · exact h
  exact ib.trans jb.symm
private theorem first_letter_injective {n : ℕ} (w : Fin (2 * n) → ℕ) {i j : Fin (2 * n)}
    (hi : ¬ ∃ k < i, w k = w i) (hj : ¬ ∃ k < j, w k = w j) (he : w i = w j) : i = j := by
  by_contra h
  rcases lt_or_gt_of_ne h with h | h
  · exact hj ⟨i, h, he⟩
  · exact hi ⟨j, h, he.symm⟩
private theorem letter_occurrences {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) {v : ℕ} (hv : v ∈ Finset.Icc 1 n) :
    (∃ i, w i = v ∧ ¬ ∃ k < i, w k = w i) ∧
      ∃ i, w i = v ∧ ∃ k < i, w k = w i := by
  obtain ⟨a, b, hab, hp⟩ := occurrence_pair hw hv
  have ha := (hp a).mpr (Or.inl rfl)
  have hb := (hp b).mpr (Or.inr rfl)
  refine ⟨⟨a, ha, ?_⟩, b, hb, a, hab, ha.trans hb.symm⟩
  rintro ⟨k, hk, he⟩
  rcases (hp k).mp (he.trans ha) with rfl | rfl
  · exact lt_irrefl _ hk
  · exact hab.asymm hk
private def steps {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) : DyckStep :=
  if ∃ j < i, w j = w i then DyckStep.D else DyckStep.U
private theorem steps_counts {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) :
    (List.ofFn (steps w)).count DyckStep.U = n ∧
      (List.ofFn (steps w)).count DyckStep.D = n := by
  have h₁ : (Finset.univ.filter (fun i => ¬ ∃ j < i, w j = w i)).card = n := by
    calc
      _ = (Finset.Icc 1 n).card := by
        refine Finset.card_bij (fun i _ => w i) ?_ ?_ ?_
        · intro i _
          exact hw.1 i
        · intro i hi j hj he
          exact first_letter_injective w (Finset.mem_filter.mp hi).2
            (Finset.mem_filter.mp hj).2 he
        · intro v hv
          obtain ⟨i, hi, hf⟩ := (letter_occurrences hw hv).1
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, hi⟩
      _ = n := by simp [Nat.card_Icc]
  have h₂ : (Finset.univ.filter (fun i => ∃ j < i, w j = w i)).card = n := by
    calc
      _ = (Finset.Icc 1 n).card := by
        refine Finset.card_bij (fun i _ => w i) ?_ ?_ ?_
        · intro i _
          exact hw.1 i
        · intro i hi j hj he
          exact second_letter_injective hw (Finset.mem_filter.mp hi).2
            (Finset.mem_filter.mp hj).2 he
        · intro v hv
          obtain ⟨i, hi, hf⟩ := (letter_occurrences hw hv).2
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩, hi⟩
      _ = n := by simp [Nat.card_Icc]
  simpa [List.count_ofFn, steps] using And.intro h₁ h₂
private theorem steps_prefix {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (m : ℕ) :
    ((List.ofFn (steps w)).take m).count DyckStep.D ≤
      ((List.ofFn (steps w)).take m).count DyckStep.U := by
  by_cases hm : m ≤ 2 * n
  · rw [← Fin.ofFn_take_eq_take_ofFn hm, List.count_ofFn, List.count_ofFn]
    let f (i : Fin m) : Fin m :=
      ⟨(firstIndex w (Fin.castLE hm i)).val,
        (Fin.le_def.mp (firstIndex_le w (Fin.castLE hm i))).trans_lt i.isLt⟩
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      have hf : Fin.castLE hm (f i) = firstIndex w (Fin.castLE hm i) := Fin.ext rfl
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      change steps w (Fin.castLE hm (f i)) = DyckStep.U
      rw [hf]
      simp [steps, firstIndex_first]
    · intro i hi j hj hij
      have hi' : ∃ k < Fin.castLE hm i, w k = w (Fin.castLE hm i) := by
        simpa [Fin.take_apply, steps] using (Finset.mem_filter.mp hi).2
      have hj' : ∃ k < Fin.castLE hm j, w k = w (Fin.castLE hm j) := by
        simpa [Fin.take_apply, steps] using (Finset.mem_filter.mp hj).2
      have hfirst : firstIndex w (Fin.castLE hm i) = firstIndex w (Fin.castLE hm j) :=
        Fin.ext (congrArg (fun x : Fin m => x.val) hij)
      have he : w (Fin.castLE hm i) = w (Fin.castLE hm j) :=
        (firstIndex_letter w _).symm.trans
          ((congrArg w hfirst).trans (firstIndex_letter w _))
      exact Fin.ext (congrArg (fun x : Fin (2 * n) => x.val)
        (second_letter_injective hw hi' hj' he))
  · rw [List.take_of_length_le (by simpa using le_of_not_ge hm)]
    exact (steps_counts hw).2.le.trans (steps_counts hw).1.symm.le
private def toDyck {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) : DyckWord :=
  ⟨List.ofFn (steps w), (steps_counts hw).1.trans (steps_counts hw).2.symm, steps_prefix hw⟩
private theorem toDyck_semilength {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) : (toDyck hw).semilength = n :=
  (steps_counts hw).1
private theorem steps_eq_second {n : ℕ} {w w' : Fin (2 * n) → ℕ}
    (h : steps w = steps w') (i : Fin (2 * n)) :
    (∃ j < i, w j = w i) ↔ ∃ j < i, w' j = w' i := by
  have hi := congrFun h i
  by_cases hs : ∃ j < i, w j = w i
  · by_cases hs' : ∃ j < i, w' j = w' i
    · exact iff_of_true hs hs'
    · simp [steps, hs, hs'] at hi
  · by_cases hs' : ∃ j < i, w' j = w' i
    · simp [steps, hs, hs'] at hi
    · exact iff_of_false hs hs'
private theorem second_suffix_card {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w)
    (hd : ∀ a b : Fin (2 * n), (∃ c < a, w c = w a) →
      (∃ c < b, w c = w b) → a < b → w b < w a)
    (i : Fin (2 * n)) (hi : ∃ j < i, w j = w i) :
    (Finset.univ.filter (fun j => (∃ k < j, w k = w j) ∧ i < j)).card = w i - 1 := by
  calc
    _ = (Finset.Icc 1 (w i - 1)).card := by
      refine Finset.card_bij (fun j _ => w j) ?_ ?_ ?_
      · intro j hj
        obtain ⟨hs, hij⟩ := (Finset.mem_filter.mp hj).2
        have hlt := hd i j hi hs hij
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hw.1 j)).1, by omega⟩
      · intro a ha b hb he
        exact second_letter_injective hw (Finset.mem_filter.mp ha).2.1
          (Finset.mem_filter.mp hb).2.1 he
      · intro v hv
        obtain ⟨hv₁, hv₂⟩ := Finset.mem_Icc.mp hv
        have hvn : v ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨hv₁, by have := (Finset.mem_Icc.mp (hw.1 i)).2; omega⟩
        obtain ⟨j, hj, hs⟩ := (letter_occurrences hw hvn).2
        have hij : i < j := by
          rcases lt_trichotomy i j with h | h | h
          · exact h
          · subst j
            omega
          · have := hd j i hs hi h
            omega
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs, hij⟩, hj⟩
    _ = w i - 1 := by simp [Nat.card_Icc]
private theorem second_values_eq {n : ℕ} {w w' : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hw' : IsStirlingPermutation n w')
    (hl : (stirlingLuckySet w).card = n) (hl' : (stirlingLuckySet w').card = n)
    (hs : steps w = steps w') (i : Fin (2 * n)) (hi : ∃ j < i, w j = w i) :
    w i = w' i := by
  have hi' := (steps_eq_second hs i).mp hi
  have he : Finset.univ.filter (fun j => (∃ k < j, w k = w j) ∧ i < j) =
      Finset.univ.filter (fun j => (∃ k < j, w' k = w' j) ∧ i < j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, steps_eq_second hs j]
  have h := congrArg Finset.card he
  rw [second_suffix_card hw ((stirlingLuckySet_card_eq_iff n w hw).mp hl) i hi,
    second_suffix_card hw' ((stirlingLuckySet_card_eq_iff n w' hw').mp hl') i hi'] at h
  have := (Finset.mem_Icc.mp (hw.1 i)).1
  have := (Finset.mem_Icc.mp (hw'.1 i)).1
  omega
private theorem later_copy {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (i : Fin (2 * n))
    (hi : ¬ ∃ j < i, w j = w i) : ∃ j > i, w j = w i := by
  obtain ⟨a, b, hab, hp⟩ := occurrence_pair hw (hw.1 i)
  rcases (hp i).mp rfl with h | h
  · subst i
    exact ⟨b, hab, (hp b).mpr (Or.inr rfl)⟩
  · exact (hi ⟨a, h.symm ▸ hab, (hp a).mpr (Or.inl rfl)⟩).elim
private theorem first_le_of_later_eq {n : ℕ} {w w' : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hw' : IsStirlingPermutation n w')
    (hs : steps w = steps w') (i : Fin (2 * n))
    (hi : ¬ ∃ j < i, w j = w i) (hi' : ¬ ∃ j < i, w' j = w' i)
    (he : ∀ j > i, w j = w' j) : w i ≤ w' i := by
  by_contra! hlt
  obtain ⟨b, hib, hb⟩ := later_copy hw i hi
  obtain ⟨d, hid, hd⟩ := later_copy hw' i hi'
  have hbd : b < d := by
    rcases lt_trichotomy b d with h | h | h
    · exact h
    · subst d
      have := he b hib
      omega
    · have := hw.lt_of_eq_of_between hid h hb.symm
      have := he d hid
      omega
  have hsb : ∃ k < b, w' k = w' b := (steps_eq_second hs b).mp ⟨i, hib, hb.symm⟩
  obtain ⟨a, b', hab', hp⟩ := occurrence_pair hw' (hw'.1 b)
  have hb' : b = b' := second_letter_injective hw' hsb
    ⟨a, hab', ((hp a).mpr (Or.inl rfl)).trans ((hp b').mpr (Or.inr rfl)).symm⟩
    ((hp b').mpr (Or.inr rfl)).symm
  subst b'
  have ha : w' a = w i := ((hp a).mpr (Or.inl rfl)).trans ((he b hib).symm.trans hb)
  rcases lt_trichotomy a i with hai | hai | hai
  · have := hw'.lt_of_eq_of_between hai hib ((hp a).mpr (Or.inl rfl))
    omega
  · subst a
    omega
  · have := hw.lt_of_eq_of_between hai hab' hb.symm
    have := he a hai
    omega
private theorem steps_injective {n : ℕ} {w w' : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hw' : IsStirlingPermutation n w')
    (hl : (stirlingLuckySet w).card = n) (hl' : (stirlingLuckySet w').card = n)
    (hs : steps w = steps w') : w = w' := by
  have h (k : ℕ) : ∀ i : Fin (2 * n), 2 * n - i.val = k → w i = w' i := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i hk
      by_cases hi : ∃ j < i, w j = w i
      · exact second_values_eq hw hw' hl hl' hs i hi
      · have hi' : ¬ ∃ j < i, w' j = w' i := by rwa [← steps_eq_second hs i]
        have he (j : Fin (2 * n)) (hij : i < j) : w j = w' j := by
          apply ih (2 * n - j.val) (by have := j.isLt; have := Fin.lt_def.mp hij; omega) j rfl
        exact le_antisymm (first_le_of_later_eq hw hw' hs i hi hi' he)
          (first_le_of_later_eq hw' hw hs.symm i hi' hi (fun j hj => (he j hj).symm))
  exact funext fun i => h _ i rfl

private def leftPos (l r : ℕ) (i : Fin (2 * l)) : Fin (2 * (l + r + 1)) :=
  ⟨i.val + 1, by have := i.isLt; omega⟩
private def rightPos (l r : ℕ) (i : Fin (2 * r)) : Fin (2 * (l + r + 1)) :=
  ⟨i.val + 2 * l + 2, by have := i.isLt; omega⟩
private def startPos (l r : ℕ) : Fin (2 * (l + r + 1)) := ⟨0, by omega⟩
private def closePos (l r : ℕ) : Fin (2 * (l + r + 1)) := ⟨2 * l + 1, by omega⟩
private def mixWord {l r : ℕ} (u : Fin (2 * l) → ℕ) (v : Fin (2 * r) → ℕ)
    (i : Fin (2 * (l + r + 1))) : ℕ :=
  if h₀ : i.val = 0 then r + 1
  else if h : i.val < 2 * l + 1 then u ⟨i.val - 1, by omega⟩ + r + 1
  else if h₂ : i.val = 2 * l + 1 then r + 1
  else v ⟨i.val - (2 * l + 2), by have := i.isLt; omega⟩
private theorem mix_start {l r : ℕ} (u : Fin (2 * l) → ℕ) (v : Fin (2 * r) → ℕ) :
    mixWord u v (startPos l r) = r + 1 := by simp [mixWord, startPos]
private theorem mix_close {l r : ℕ} (u : Fin (2 * l) → ℕ) (v : Fin (2 * r) → ℕ) :
    mixWord u v (closePos l r) = r + 1 := by simp [mixWord, closePos]
private theorem mix_left {l r : ℕ} (u : Fin (2 * l) → ℕ) (v : Fin (2 * r) → ℕ)
    (i : Fin (2 * l)) : mixWord u v (leftPos l r i) = u i + r + 1 := by
  have hi := i.isLt
  simp [mixWord, leftPos, show i.val + 1 < 2 * l + 1 by omega]
private theorem mix_right {l r : ℕ} (u : Fin (2 * l) → ℕ) (v : Fin (2 * r) → ℕ)
    (i : Fin (2 * r)) : mixWord u v (rightPos l r i) = v i := by
  simp [mixWord, rightPos, show ¬i.val + 2 * l + 2 < 2 * l + 1 by omega,
    show ¬i.val + 2 * l + 2 = 2 * l + 1 by omega]
private theorem position_cases (l r : ℕ) (i : Fin (2 * (l + r + 1))) :
    i = startPos l r ∨ (∃ j, i = leftPos l r j) ∨ i = closePos l r ∨
      ∃ j, i = rightPos l r j := by
  by_cases h₀ : i.val = 0
  · exact Or.inl (Fin.ext h₀)
  by_cases h₁ : i.val < 2 * l + 1
  · refine Or.inr (Or.inl ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩)
    simp only [leftPos, Fin.val_mk]
    omega
  by_cases h₂ : i.val = 2 * l + 1
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h₂)))
  refine Or.inr (Or.inr (Or.inr ⟨⟨i.val - (2 * l + 2), by have := i.isLt; omega⟩,
    Fin.ext ?_⟩))
  simp only [rightPos, Fin.val_mk]
  omega
private theorem mix_bounds {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (hv : IsStirlingPermutation r v)
    (i : Fin (2 * (l + r + 1))) : mixWord u v i ∈ Finset.Icc 1 (l + r + 1) := by
  rcases position_cases l r i with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
  · rw [mix_start]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [mix_left]
    have := Finset.mem_Icc.mp (hu.1 j)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [mix_close]
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · rw [mix_right]
    have := Finset.mem_Icc.mp (hv.1 j)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
private theorem mix_large {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hv : IsStirlingPermutation r v) (i : Fin (2 * (l + r + 1)))
    (hi : r + 1 < mixWord u v i) : ∃ j, i = leftPos l r j := by
  rcases position_cases l r i with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
  · rw [mix_start] at hi
    omega
  · exact ⟨j, rfl⟩
  · rw [mix_close] at hi
    omega
  · rw [mix_right] at hi
    have := Finset.mem_Icc.mp (hv.1 j)
    omega
private theorem mix_small {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (i : Fin (2 * (l + r + 1)))
    (hi : mixWord u v i < r + 1) : ∃ j, i = rightPos l r j := by
  rcases position_cases l r i with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
  · rw [mix_start] at hi
    omega
  · rw [mix_left] at hi
    have := Finset.mem_Icc.mp (hu.1 j)
    omega
  · rw [mix_close] at hi
    omega
  · exact ⟨j, rfl⟩
private theorem mix_root {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (hv : IsStirlingPermutation r v)
    (i : Fin (2 * (l + r + 1))) :
    mixWord u v i = r + 1 ↔ i = startPos l r ∨ i = closePos l r := by
  constructor
  · intro hi
    rcases position_cases l r i with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact Or.inl rfl
    · rw [mix_left] at hi
      have := Finset.mem_Icc.mp (hu.1 j)
      omega
    · exact Or.inr rfl
    · rw [mix_right] at hi
      have := Finset.mem_Icc.mp (hv.1 j)
      omega
  · rintro (rfl | rfl)
    · exact mix_start u v
    · exact mix_close u v

private theorem mix_count {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (hv : IsStirlingPermutation r v)
    (x : ℕ) (hx : x ∈ Finset.Icc 1 (l + r + 1)) :
    (Finset.univ.filter (fun i => mixWord u v i = x)).card = 2 := by
  rcases lt_trichotomy x (r + 1) with h | h | h
  · have hxr : x ∈ Finset.Icc 1 r :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx).1, by omega⟩
    apply Eq.trans ?_ (hv.2.1 x hxr)
    symm
    refine Finset.card_bij (fun i _ => rightPos l r i) ?_ ?_ ?_
    · intro i hi
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (mix_right u v i).trans (Finset.mem_filter.mp hi).2⟩
    · intro i _ j _ he
      apply Fin.ext
      have he' := congrArg (fun q : Fin (2 * (l + r + 1)) => q.val) he
      simp only [rightPos, Fin.val_mk] at he'
      omega
    · intro j hj
      have he := (Finset.mem_filter.mp hj).2
      obtain ⟨i, rfl⟩ := mix_small hu j (he ▸ h)
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      simpa only [mix_right] using he
  · subst x
    have he : Finset.univ.filter (fun i => mixWord u v i = r + 1) =
        {startPos l r, closePos l r} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mix_root hu hv,
        Finset.mem_insert, Finset.mem_singleton]
    rw [he]
    simp [show startPos l r ≠ closePos l r from fun h => by
      have := congrArg (fun q : Fin (2 * (l + r + 1)) => q.val) h
      simp only [startPos, closePos, Fin.val_mk] at this
      omega]
  · have hxl : x - (r + 1) ∈ Finset.Icc 1 l :=
      Finset.mem_Icc.mpr ⟨by omega, by have := (Finset.mem_Icc.mp hx).2; omega⟩
    apply Eq.trans ?_ (hu.2.1 (x - (r + 1)) hxl)
    symm
    refine Finset.card_bij (fun i _ => leftPos l r i) ?_ ?_ ?_
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [mix_left, (Finset.mem_filter.mp hi).2]
      omega
    · intro i _ j _ he
      apply Fin.ext
      have he' := congrArg (fun q : Fin (2 * (l + r + 1)) => q.val) he
      simp only [leftPos, Fin.val_mk] at he'
      omega
    · intro j hj
      have he := (Finset.mem_filter.mp hj).2
      obtain ⟨i, rfl⟩ := mix_large hv j (he ▸ h)
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [mix_left] at he
      omega
private theorem mix_between {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (hv : IsStirlingPermutation r v)
    {a b c : Fin (2 * (l + r + 1))} (hab : a < b) (hbc : b < c)
    (he : mixWord u v a = mixWord u v c) : mixWord u v a < mixWord u v b := by
  rcases lt_trichotomy (mixWord u v a) (r + 1) with ha | ha | ha
  · obtain ⟨i, rfl⟩ := mix_small hu a ha
    obtain ⟨k, rfl⟩ := mix_small hu c (he ▸ ha)
    have hb : 2 * l + 2 ≤ b.val := by
      have := Fin.lt_def.mp hab
      simp only [rightPos, Fin.val_mk] at this
      omega
    have hbl : b.val - (2 * l + 2) < 2 * r := by have := b.isLt; omega
    let j : Fin (2 * r) := ⟨b.val - (2 * l + 2), hbl⟩
    have eb : b = rightPos l r j := Fin.ext (by simp [rightPos, j]; omega)
    rw [eb]
    simp only [mix_right] at he ⊢
    apply hv.lt_of_eq_of_between (i := i) (j := j) (k := k) ?_ ?_ he
    · have := Fin.lt_def.mp hab
      change i.val < j.val
      simp only [rightPos, Fin.val_mk] at this
      dsimp [j]
      omega
    · have := Fin.lt_def.mp hbc
      change j.val < k.val
      simp only [rightPos, Fin.val_mk] at this
      dsimp [j]
      omega
  · have hc := (mix_root hu hv c).mp (he.symm.trans ha)
    have haa := (mix_root hu hv a).mp ha
    rcases haa with rfl | rfl <;> rcases hc with rfl | rfl
    · exact (lt_irrefl _ (hab.trans hbc)).elim
    · have hb₁ : 0 < b.val := Fin.lt_def.mp hab
      have hb₂ : b.val < 2 * l + 1 := Fin.lt_def.mp hbc
      let j : Fin (2 * l) := ⟨b.val - 1, by omega⟩
      have eb : b = leftPos l r j := Fin.ext (by simp [leftPos, j]; omega)
      rw [eb, mix_start, mix_left]
      have := (Finset.mem_Icc.mp (hu.1 j)).1
      omega
    · have := Fin.lt_def.mp (hab.trans hbc)
      simp only [startPos, closePos, Fin.val_mk] at this
      omega
    · exact (lt_irrefl _ (hab.trans hbc)).elim
  · obtain ⟨i, rfl⟩ := mix_large hv a ha
    obtain ⟨k, rfl⟩ := mix_large hv c (he ▸ ha)
    have hb₁ : 0 < b.val := by
      have := Fin.lt_def.mp hab
      simp only [leftPos, Fin.val_mk] at this
      omega
    have hb₂ : b.val < 2 * l + 1 := by
      have := Fin.lt_def.mp hbc
      have hk := k.isLt
      simp only [leftPos, Fin.val_mk] at this
      omega
    let j : Fin (2 * l) := ⟨b.val - 1, by omega⟩
    have eb : b = leftPos l r j := Fin.ext (by simp [leftPos, j]; omega)
    rw [eb]
    simp only [mix_left] at he ⊢
    have he' : u i = u k := by omega
    have hij : i < j := by
      have := Fin.lt_def.mp hab
      change i.val < j.val
      simp only [leftPos, Fin.val_mk] at this
      dsimp [j]
      omega
    have hjk : j < k := by
      have := Fin.lt_def.mp hbc
      change j.val < k.val
      simp only [leftPos, Fin.val_mk] at this
      dsimp [j]
      omega
    exact Nat.add_lt_add_right (Nat.add_lt_add_right (hu.lt_of_eq_of_between hij hjk he') r) 1
private theorem mix_stirling {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (hv : IsStirlingPermutation r v) :
    IsStirlingPermutation (l + r + 1) (mixWord u v) := by
  refine ⟨mix_bounds hu hv, mix_count hu hv, ?_⟩
  intro x _ a b c hab hbc ha hc
  exact ha ▸ mix_between hu hv hab hbc (ha.trans hc.symm)

private theorem mix_second_left {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (hv : IsStirlingPermutation r v) (i : Fin (2 * l)) :
    (∃ j < leftPos l r i, mixWord u v j = mixWord u v (leftPos l r i)) ↔
      ∃ j < i, u j = u i := by
  constructor
  · rintro ⟨j, hj, he⟩
    have hlarge : r + 1 < mixWord u v j := by
      rw [he, mix_left]
      have := (Finset.mem_Icc.mp (hu.1 i)).1
      omega
    obtain ⟨k, rfl⟩ := mix_large hv j hlarge
    simp only [mix_left] at he
    refine ⟨k, ?_, by omega⟩
    have := Fin.lt_def.mp hj
    simp only [leftPos, Fin.val_mk] at this
    exact Fin.lt_def.mpr (by omega)
  · rintro ⟨j, hj, he⟩
    refine ⟨leftPos l r j, ?_, by simp [mix_left, he]⟩
    change j.val + 1 < i.val + 1
    exact Nat.add_lt_add_right hj 1
private theorem mix_second_right {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (hv : IsStirlingPermutation r v) (i : Fin (2 * r)) :
    (∃ j < rightPos l r i, mixWord u v j = mixWord u v (rightPos l r i)) ↔
      ∃ j < i, v j = v i := by
  constructor
  · rintro ⟨j, hj, he⟩
    have hsmall : mixWord u v j < r + 1 := by
      rw [he, mix_right]
      have := (Finset.mem_Icc.mp (hv.1 i)).2
      omega
    obtain ⟨k, rfl⟩ := mix_small hu j hsmall
    simp only [mix_right] at he
    refine ⟨k, ?_, he⟩
    have := Fin.lt_def.mp hj
    simp only [rightPos, Fin.val_mk] at this
    exact Fin.lt_def.mpr (by omega)
  · rintro ⟨j, hj, he⟩
    refine ⟨rightPos l r j, ?_, by simp [mix_right, he]⟩
    change j.val + 2 * l + 2 < i.val + 2 * l + 2
    exact Nat.add_lt_add_right (Nat.add_lt_add_right hj (2 * l)) 2
private theorem mix_second_start {l r : ℕ} (u : Fin (2 * l) → ℕ) (v : Fin (2 * r) → ℕ) :
    ¬ ∃ j < startPos l r, mixWord u v j = mixWord u v (startPos l r) := by
  rintro ⟨j, hj, _⟩
  exact (Nat.not_lt_zero j.val) (Fin.lt_def.mp hj)
private theorem mix_second_close {l r : ℕ} (u : Fin (2 * l) → ℕ) (v : Fin (2 * r) → ℕ) :
    ∃ j < closePos l r, mixWord u v j = mixWord u v (closePos l r) := by
  exact ⟨startPos l r, Fin.lt_def.mpr (by simp [startPos, closePos]),
    (mix_start u v).trans (mix_close u v).symm⟩
private theorem mix_lucky {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (hv : IsStirlingPermutation r v)
    (hlu : (stirlingLuckySet u).card = l) (hlv : (stirlingLuckySet v).card = r) :
    (stirlingLuckySet (mixWord u v)).card = l + r + 1 := by
  apply (stirlingLuckySet_card_eq_iff _ _ (mix_stirling hu hv)).mpr
  have hdu := (stirlingLuckySet_card_eq_iff l u hu).mp hlu
  have hdv := (stirlingLuckySet_card_eq_iff r v hv).mp hlv
  intro a b ha hb hab
  rcases position_cases l r a with rfl | ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact (mix_second_start u v ha).elim
  · rcases position_cases l r b with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact (mix_second_start u v hb).elim
    · simp only [mix_left]
      apply Nat.add_lt_add_right (Nat.add_lt_add_right (hdu i j
        ((mix_second_left hu hv i).mp ha) ((mix_second_left hu hv j).mp hb) ?_) r) 1
      have := Fin.lt_def.mp hab
      simp only [leftPos, Fin.val_mk] at this
      exact Fin.lt_def.mpr (by omega)
    · rw [mix_close, mix_left]
      have := (Finset.mem_Icc.mp (hu.1 i)).1
      omega
    · rw [mix_right, mix_left]
      have := Finset.mem_Icc.mp (hu.1 i)
      have := Finset.mem_Icc.mp (hv.1 j)
      omega
  · rcases position_cases l r b with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact (mix_second_start u v hb).elim
    · have hj := j.isLt
      have hh := Fin.lt_def.mp hab
      simp only [closePos, leftPos, Fin.val_mk] at hh
      omega
    · exact (lt_irrefl _ hab).elim
    · rw [mix_right, mix_close]
      have := (Finset.mem_Icc.mp (hv.1 j)).2
      omega
  · rcases position_cases l r b with rfl | ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · exact (mix_second_start u v hb).elim
    · have hj := j.isLt
      have hh := Fin.lt_def.mp hab
      simp only [rightPos, leftPos, Fin.val_mk] at hh
      omega
    · have hh := Fin.lt_def.mp hab
      simp only [rightPos, closePos, Fin.val_mk] at hh
      omega
    · rw [mix_right, mix_right]
      apply hdv i j ((mix_second_right hu hv i).mp ha) ((mix_second_right hu hv j).mp hb)
      have hh := Fin.lt_def.mp hab
      simp only [rightPos, Fin.val_mk] at hh
      exact Fin.lt_def.mpr (by omega)

private theorem mix_steps {l r : ℕ} {u : Fin (2 * l) → ℕ} {v : Fin (2 * r) → ℕ}
    (hu : IsStirlingPermutation l u) (hv : IsStirlingPermutation r v) :
    List.ofFn (steps (mixWord u v)) =
      DyckStep.U :: (List.ofFn (steps u) ++ DyckStep.D :: List.ofFn (steps v)) := by
  apply List.ext_getElem (by simp; omega)
  intro i hi _
  have hi' : i < 2 * (l + r + 1) := by simpa only [List.length_ofFn] using hi
  rw [List.getElem_ofFn]
  by_cases h₀ : i = 0
  · subst i
    have he : (⟨0, hi'⟩ : Fin (2 * (l + r + 1))) = startPos l r := Fin.ext rfl
    rw [he]
    simp [steps, mix_second_start]
  by_cases h₁ : i < 2 * l + 1
  · let j : Fin (2 * l) := ⟨i - 1, by omega⟩
    have he : (⟨i, hi'⟩ : Fin (2 * (l + r + 1))) = leftPos l r j :=
      Fin.ext (by simp [leftPos, j]; omega)
    rw [he]
    have hstep : steps (mixWord u v) (leftPos l r j) = steps u j := by
      simp only [steps, mix_second_left hu hv]
    rw [hstep]
    simp [List.getElem_cons, h₀, List.length_ofFn,
      show i - 1 < 2 * l by omega, j]
  by_cases h₂ : i = 2 * l + 1
  · subst i
    have he : (⟨2 * l + 1, hi'⟩ : Fin (2 * (l + r + 1))) = closePos l r := Fin.ext rfl
    rw [he]
    simp [steps, mix_second_close, List.getElem_cons, List.length_ofFn]
  · let j : Fin (2 * r) := ⟨i - (2 * l + 2), by omega⟩
    have he : (⟨i, hi'⟩ : Fin (2 * (l + r + 1))) = rightPos l r j :=
      Fin.ext (by simp [rightPos, j]; omega)
    rw [he]
    have hstep : steps (mixWord u v) (rightPos l r j) = steps v j := by
      simp only [steps, mix_second_right hu hv]
    rw [hstep]
    simp [List.getElem_cons, h₀, List.getElem_append, List.length_ofFn,
      show ¬i - 1 < 2 * l by omega, show i - 1 - 2 * l ≠ 0 by omega, j,
      show i - 1 - 2 * l - 1 = i - (2 * l + 2) by omega]
private theorem word_exists (p : DyckWord) :
    ∃ w : Fin (2 * p.semilength) → ℕ,
      IsStirlingPermutation p.semilength w ∧ (stirlingLuckySet w).card = p.semilength ∧
        List.ofFn (steps w) = p.toList := by
  by_cases hp : p = 0
  · subst p
    refine ⟨Fin.elim0, ?_, ?_, ?_⟩
    · simp [IsStirlingPermutation]
    · change (stirlingLuckySet (n := 0) Fin.elim0).card = 0
      apply Finset.card_eq_zero.mpr
      ext x
      constructor
      · intro hx
        obtain ⟨i, _, _⟩ := Finset.mem_image.mp hx
        exact Fin.elim0 i
      · simp
    · rfl
  · obtain ⟨u, hu, hlu, heu⟩ := word_exists p.insidePart
    obtain ⟨v, hv, hlv, hev⟩ := word_exists p.outsidePart
    have he := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hp
    rw [← he]
    refine ⟨mixWord u v, mix_stirling hu hv, mix_lucky hu hv hlu hlv, ?_⟩
    rw [mix_steps hu hv, heu, hev]
    have h := congrArg DyckWord.toList (DyckWord.nest_insidePart_add_outsidePart hp)
    change (DyckStep.U :: p.insidePart.toList ++ [DyckStep.D]) ++
      p.outsidePart.toList = p.toList at h
    simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append] using h
termination_by p.semilength
decreasing_by exacts [DyckWord.semilength_insidePart_lt hp, DyckWord.semilength_outsidePart_lt hp]

private noncomputable def extremelyLuckyEquiv (n : ℕ) :
    {w : Fin (2 * n) → ℕ // IsStirlingPermutation n w ∧ (stirlingLuckySet w).card = n} ≃
      {p : DyckWord // p.semilength = n} := by
  refine Equiv.ofBijective (fun w => ⟨toDyck w.property.1, toDyck_semilength w.property.1⟩) ?_
  constructor
  · intro a b h
    apply Subtype.ext
    apply steps_injective a.property.1 b.property.1 a.property.2 b.property.2
    have he := congrArg (fun p : {p : DyckWord // p.semilength = n} => p.val.toList) h
    exact List.ofFn_injective he
  · intro p
    have h := word_exists p.val
    rw [p.property] at h
    obtain ⟨w, hw, hl, he⟩ := h
    refine ⟨⟨w, hw, hl⟩, ?_⟩
    apply Subtype.ext
    exact DyckWord.ext he

/-- **Extremely lucky Stirling permutations and Dyck words.** For every natural number $n$, there
is a bijection between the Stirling permutations $w$ of order $n$ that are extremely lucky, that
is, whose set $\mathrm{Lucky}(w)$ of lucky cars has exactly $n$ elements, and the Dyck words of
semilength $n$ (valid parenthesizations of $n$ pairs of parentheses).

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Theorem 18 (`jis-2024-24.6.7-thm-18`). -/
public theorem extremely_lucky_stirling_equiv_dyckWord (n : ℕ) :
    Nonempty ({w : Fin (2 * n) → ℕ // IsStirlingPermutation n w ∧ (stirlingLuckySet w).card = n} ≃
      {p : DyckWord // p.semilength = n}) :=
  ⟨extremelyLuckyEquiv n⟩

/-- **Extremely lucky Stirling permutations are counted by the Catalan numbers.** For every
positive integer $n$, the number of Stirling permutations $w$ of order $n$ that are extremely
lucky, that is, whose set $\mathrm{Lucky}(w)$ of lucky cars has exactly $n$ elements, is the
Catalan number $C_n$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Corollary 2.14 (`jis-2024-24.6.7-cor-20`). -/
public theorem card_extremely_lucky_stirling (n : ℕ) (hn : 1 ≤ n) :
    Nat.card {w : Fin (2 * n) → ℕ // IsStirlingPermutation n w ∧ (stirlingLuckySet w).card = n} =
      catalan n
    := by
  cases n with
  | zero => exact (Nat.not_succ_le_zero 0 hn).elim
  | succ n =>
    rw [Nat.card_congr (extremelyLuckyEquiv (n + 1)), Nat.card_eq_fintype_card]
    exact DyckWord.card_dyckWord_semilength_eq_catalan (n + 1)

end

end MetaMathlibExt

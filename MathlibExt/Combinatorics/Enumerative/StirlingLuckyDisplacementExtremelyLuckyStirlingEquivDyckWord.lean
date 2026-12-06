/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Count

/-!
# Extremely lucky Stirling permutations and Dyck words

The first and second occurrences of an extremely lucky Stirling permutation encode a Dyck word.
The encoding is injective, and nesting and concatenation construct its inverse recursively.
This proves the existence of a bijection at each semilength.

## References

* L. Colmenarejo, A. Dawkins, J. Elder, P. E. Harris, K. J. Harry,
  S. Kara, D. Smith, and B. E. Tenner, *On the Lucky and Displacement Statistics of
  Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7
  (arXiv:2403.03280), Theorem 18.
-/

namespace MetaMathlibExt

@[expose] public section

private def firstOccurrence {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) : Prop :=
  ¬ ∃ j < i, w j = w i
private instance {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) :
    Decidable (firstOccurrence w i) := by
  unfold firstOccurrence
  infer_instance
private theorem occurrence_pair {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (v : ℕ) (hv : v ∈ Finset.Icc 1 n) :
    ∃ a b : Fin (2 * n), a < b ∧ (∀ i, w i = v ↔ i = a ∨ i = b) := by
  obtain ⟨a, b, hab, hf⟩ := Finset.card_eq_two.mp (hw.2.1 v hv)
  have fibers (i) : w i = v ↔ i = a ∨ i = b := by
    have h := Finset.ext_iff.mp hf i
    simpa using h
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact ⟨a, b, hab, fibers⟩
  · exact ⟨b, a, hba, fun i => (fibers i).trans or_comm⟩
private theorem first_in_pair {n : ℕ} {w : Fin (2 * n) → ℕ} {v : ℕ}
    {a b : Fin (2 * n)} (hab : a < b) (hf : ∀ i, w i = v ↔ i = a ∨ i = b)
    (i : Fin (2 * n)) (hi : w i = v) : firstOccurrence w i ↔ i = a := by
  have ha : w a = v := (hf a).mpr (Or.inl rfl)
  rcases (hf i).mp hi with rfl | rfl
  · constructor
    · exact fun _ => rfl
    · intro _ ⟨j, hja, hj⟩
      rcases (hf j).mp (hj.trans ha) with rfl | rfl
      · exact hja.false
      · exact (hab.trans hja).false
  · constructor
    · intro h
      exact False.elim (h ⟨a, hab, ha.trans hi.symm⟩)
    · exact fun h => False.elim (hab.ne h.symm)
private theorem first_injective {n : ℕ} {w : Fin (2 * n) → ℕ}
    {a b : Fin (2 * n)} (ha : firstOccurrence w a) (hb : firstOccurrence w b)
    (he : w a = w b) : a = b := by
  rcases lt_trichotomy a b with h | h | h
  · exact False.elim (hb ⟨a, h, he⟩)
  · exact h
  · exact False.elim (ha ⟨b, h, he.symm⟩)
private theorem second_injective {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) {a b : Fin (2 * n)}
    (ha : ¬ firstOccurrence w a) (hb : ¬ firstOccurrence w b)
    (he : w a = w b) : a = b := by
  obtain ⟨l, r, hlr, hf⟩ := occurrence_pair hw (w a) (hw.1 a)
  have hfa := first_in_pair hlr hf a rfl
  have hfb := first_in_pair hlr hf b he.symm
  have har : a = r := (hf a).mp rfl |>.resolve_left (mt hfa.mpr ha)
  have hbr : b = r := (hf b).mp he.symm |>.resolve_left (mt hfb.mpr hb)
  exact har.trans hbr.symm
private theorem earlier_first {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (i : Fin (2 * n))
    (hi : ¬ firstOccurrence w i) :
    ∃ a < i, firstOccurrence w a ∧ w a = w i := by
  obtain ⟨a, b, hab, hf⟩ := occurrence_pair hw (w i) (hw.1 i)
  have ha : w a = w i := (hf a).mpr (Or.inl rfl)
  have hia : i ≠ a := mt (first_in_pair hab hf i rfl).mpr hi
  have hib : i = b := ((hf i).mp rfl).resolve_left hia
  exact ⟨a, hib ▸ hab, (first_in_pair hab hf a ha).mpr rfl, ha⟩
private def firsts {n : ℕ} (w : Fin (2 * n) → ℕ) (k : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i => i.val < k ∧ firstOccurrence w i
private def seconds {n : ℕ} (w : Fin (2 * n) → ℕ) (k : ℕ) : Finset (Fin (2 * n)) :=
  Finset.univ.filter fun i => i.val < k ∧ ¬ firstOccurrence w i
private theorem prefix_card {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (k : ℕ) : (seconds w k).card ≤ (firsts w k).card := by
  have injF : Set.InjOn w (firsts w k) := by
    intro a ha b hb he
    exact first_injective (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2 he
  have injS : Set.InjOn w (seconds w k) := by
    intro a ha b hb he
    exact second_injective hw (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2 he
  rw [← Finset.card_image_of_injOn injF, ← Finset.card_image_of_injOn injS]
  apply Finset.card_le_card
  intro v hv
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨a, hai, ha, he⟩ := earlier_first hw i (Finset.mem_filter.mp hi).2.2
  exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨lt_trans hai (Finset.mem_filter.mp hi).2.1, ha⟩⟩, he⟩
private theorem firsts_card {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) : (firsts w (2 * n)).card = n := by
  have inj : Set.InjOn w (firsts w (2 * n)) := by
    intro a ha b hb he
    exact first_injective (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2 he
  have image : (firsts w (2 * n)).image w = Finset.Icc 1 n := by
    ext v
    constructor
    · rintro hv
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact hw.1 i
    · intro hv
      obtain ⟨a, b, hab, hf⟩ := occurrence_pair hw v hv
      have ha : w a = v := (hf a).mpr (Or.inl rfl)
      exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, a.isLt, (first_in_pair hab hf a ha).mpr rfl⟩, ha⟩
  rw [← Finset.card_image_of_injOn inj, image, Nat.card_Icc]
  omega
private theorem count_take_ofFn {m : ℕ} (f : Fin m → DyckStep) (k : ℕ) (s : DyckStep) :
    ((List.ofFn f).take k).count s =
      (Finset.univ.filter fun i => i.val < k ∧ f i = s).card := by
  by_cases hk : k ≤ m
  · rw [← Fin.ofFn_take_eq_take_ofFn hk f, List.count_ofFn]
    apply Finset.card_bij (fun i _ => Fin.castLE hk i)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact ⟨i.isLt, hi⟩
    · intro i hi j hj he
      exact Fin.ext (congrArg (fun i : Fin m => i.val) he)
    · intro j hj
      have h := (Finset.mem_filter.mp hj).2
      refine ⟨⟨j.val, h.1⟩, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        exact ⟨Finset.mem_univ _, by simpa only [Fin.take_apply, Fin.castLE_mk, Fin.eta] using h.2⟩
      · exact Fin.ext rfl
  · rw [List.take_of_length_le (by simpa using le_of_not_ge hk), List.count_ofFn]
    congr 1
    ext i
    simp [lt_of_lt_of_le i.isLt (le_of_not_ge hk)]
private def occurrenceStep {n : ℕ} (w : Fin (2 * n) → ℕ) (i : Fin (2 * n)) : DyckStep :=
  if firstOccurrence w i then DyckStep.U else DyckStep.D
private theorem occurrence_count {n : ℕ} (w : Fin (2 * n) → ℕ) (k : ℕ) :
    (((List.ofFn (occurrenceStep w)).take k).count DyckStep.U = (firsts w k).card) ∧
    (((List.ofFn (occurrenceStep w)).take k).count DyckStep.D = (seconds w k).card) := by
  simp only [count_take_ofFn]
  constructor <;> congr 1 <;> ext i <;> simp [firsts, seconds, occurrenceStep]
private def occurrenceWord {n : ℕ} (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) : DyckWord where
  toList := List.ofFn (occurrenceStep w)
  count_U_eq_count_D := by
    have hc := occurrence_count w (2 * n)
    rw [List.take_of_length_le (by simp)] at hc
    rw [hc.1, hc.2]
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (2 * n)))) (firstOccurrence w)
    have hf := firsts_card hw
    have eF : firsts w (2 * n) = Finset.univ.filter (firstOccurrence w) := by
      ext i
      simp [firsts]
    have eS : seconds w (2 * n) = Finset.univ.filter fun i => ¬ firstOccurrence w i := by
      ext i
      simp [seconds]
    rw [← eF, ← eS, Finset.card_univ, Fintype.card_fin] at h
    omega
  count_D_le_count_U k := by
    rw [(occurrence_count w k).1, (occurrence_count w k).2]
    exact prefix_card hw k
private theorem occurrenceWord_semilength {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) : (occurrenceWord w hw).semilength = n := by
  have h := (occurrence_count w (2 * n)).1
  rw [List.take_of_length_le (by simp)] at h
  exact h.trans (firsts_card hw)
private theorem second_value_card {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hl : (stirlingLuckySet w).card = n)
    (i : Fin (2 * n)) (hi : ¬ firstOccurrence w i) :
    w i = (Finset.univ.filter fun j => i ≤ j ∧ ¬ firstOccurrence w j).card := by
  let s := Finset.univ.filter fun j => i ≤ j ∧ ¬ firstOccurrence w j
  have dec := (stirlingLuckySet_card_eq_iff n w hw).mp hl
  have inj : Set.InjOn w s := by
    intro a ha b hb he
    exact second_injective hw (Finset.mem_filter.mp ha).2.2 (Finset.mem_filter.mp hb).2.2 he
  have image : s.image w = Finset.Icc 1 (w i) := by
    ext v
    constructor
    · intro hv
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      have h := (Finset.mem_filter.mp hj).2
      apply Finset.mem_Icc.mpr
      refine ⟨(Finset.mem_Icc.mp (hw.1 j)).1, ?_⟩
      rcases h.1.eq_or_lt with he | he
      · exact he ▸ le_rfl
      · exact (dec i j (not_not.mp hi) (not_not.mp h.2) he).le
    · intro hv
      have h := Finset.mem_Icc.mp hv
      have hvn : v ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr
        ⟨h.1, h.2.trans (Finset.mem_Icc.mp (hw.1 i)).2⟩
      obtain ⟨a, b, hab, hf⟩ := occurrence_pair hw v hvn
      have hb : w b = v := (hf b).mpr (Or.inr rfl)
      have hs : ¬ firstOccurrence w b := by
        rw [first_in_pair hab hf b hb]
        exact hab.ne.symm
      have hib : i ≤ b := by
        by_contra hn
        have hbi : b < i := lt_of_not_ge hn
        have hd := dec b i (not_not.mp hs) (not_not.mp hi) hbi
        omega
      exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hib, hs⟩, hb⟩
  have hc := Finset.card_image_of_injOn inj
  rw [image, Nat.card_Icc] at hc
  simpa using hc
private theorem same_second_values {n : ℕ} {w w' : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hl : (stirlingLuckySet w).card = n)
    (hw' : IsStirlingPermutation n w') (hl' : (stirlingLuckySet w').card = n)
    (he : ∀ i, firstOccurrence w i ↔ firstOccurrence w' i)
    (i : Fin (2 * n)) (hi : ¬ firstOccurrence w i) : w i = w' i := by
  rw [second_value_card hw hl i hi, second_value_card hw' hl' i (mt (he i).mpr hi)]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, he j]
private theorem occurrence_injective {n : ℕ} {w w' : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (hl : (stirlingLuckySet w).card = n)
    (hw' : IsStirlingPermutation n w') (hl' : (stirlingLuckySet w').card = n)
    (he : ∀ i, firstOccurrence w i ↔ firstOccurrence w' i) : w = w' := by
  have second := same_second_values hw hl hw' hl' he
  have pair_first (u : Fin (2 * n) → ℕ) (hu : IsStirlingPermutation n u)
      (i : Fin (2 * n)) (hi : firstOccurrence u i) :
      ∃ b, i < b ∧ u b = u i ∧ ¬ firstOccurrence u b := by
    obtain ⟨a, b, hab, hf⟩ := occurrence_pair hu (u i) (hu.1 i)
    have hia := (first_in_pair hab hf i rfl).mp hi
    subst a
    have hb : u b = u i := (hf b).mpr (Or.inr rfl)
    exact ⟨b, hab, hb, by rw [first_in_pair hab hf b hb]; exact hab.ne.symm⟩
  funext i
  refine (WellFounded.induction (measure (fun i : Fin (2 * n) => 2 * n - i.val)).wf
    (C := fun i => w i = w' i) i ?_)
  intro i ih
  by_cases hi : firstOccurrence w i
  · have hi' := (he i).mp hi
    obtain ⟨b, hib, hb, hsb⟩ := pair_first w hw i hi
    obtain ⟨b', hib', hb', hsb'⟩ := pair_first w' hw' i hi'
    have eqb : w' b = w i := (second b hsb).symm.trans hb
    have eqb' : w b' = w' i := (second b' (mt (he b').mp hsb')).trans hb'
    obtain ⟨a, r, har, hf⟩ := occurrence_pair hw' (w i) (hw.1 i)
    have hbr : b = r := ((hf b).mp eqb).resolve_left (by
      intro hba
      have hfb := (first_in_pair har hf b eqb).mpr hba
      exact hsb ((he b).mpr hfb))
    have ha : w' a = w i := (hf a).mpr (Or.inl rfl)
    have hai : a ≤ i := by
      by_contra hn
      have hia : i < a := lt_of_not_ge hn
      have hwa : w a = w i := (ih a (by change 2 * n - a.val < 2 * n - i.val; omega)).trans ha
      have hbetween := hw.lt_of_eq_of_between hia (hbr.symm ▸ har) hb.symm
      omega
    rcases hai.eq_or_lt with hai | hai
    · exact hai ▸ ha.symm
    · obtain ⟨a', r', har', hf'⟩ := occurrence_pair hw (w' i) (hw'.1 i)
      have hbr' : b' = r' := ((hf' b').mp eqb').resolve_left (by
        intro hba
        have hfb := (first_in_pair har' hf' b' eqb').mpr hba
        exact hsb' ((he b').mp hfb))
      have ha' : w a' = w' i := (hf' a').mpr (Or.inl rfl)
      have ha'i : a' ≤ i := by
        by_contra hn
        have hia' : i < a' := lt_of_not_ge hn
        have hwa' : w' a' = w' i :=
          (ih a' (by change 2 * n - a'.val < 2 * n - i.val; omega)).symm.trans ha'
        have hbetween := hw'.lt_of_eq_of_between hia' (hbr'.symm ▸ har') hb'.symm
        omega
      rcases ha'i.eq_or_lt with ha'i | ha'i
      · exact ha'i ▸ ha'
      · have h1 := hw'.lt_of_eq_of_between hai (hbr ▸ hib) (ha.trans ((hf r).mpr (Or.inr rfl)).symm)
        have h2 := hw.lt_of_eq_of_between ha'i (hbr' ▸ hib')
          (ha'.trans ((hf' r').mpr (Or.inr rfl)).symm)
        omega
  · exact second i hi
private def joined {a b : ℕ} (u : Fin (2 * a) → ℕ) (v : Fin (2 * b) → ℕ)
    (i : Fin (2 * (a + b + 1))) : ℕ :=
  if h : i.val = 0 ∨ i.val = 2 * a + 1 then b + 1
  else if h' : i.val < 2 * a + 1 then
    u ⟨i.val - 1, by omega⟩ + (b + 1)
  else v ⟨i.val - (2 * a + 2), by omega⟩
private def leftIndex {a b : ℕ} (i : Fin (2 * a)) : Fin (2 * (a + b + 1)) :=
  ⟨i.val + 1, by omega⟩
private def rightIndex {a b : ℕ} (i : Fin (2 * b)) : Fin (2 * (a + b + 1)) :=
  ⟨2 * a + 2 + i.val, by omega⟩
private theorem joined_left {a b : ℕ} (u : Fin (2 * a) → ℕ) (v : Fin (2 * b) → ℕ)
    (i : Fin (2 * a)) : joined u v (leftIndex i) = u i + (b + 1) := by
  rw [joined, dite_eq_right (by simp only [leftIndex]; omega),
    dite_eq_left (by simp only [leftIndex]; omega)]
  congr 2
private theorem joined_right {a b : ℕ} (u : Fin (2 * a) → ℕ) (v : Fin (2 * b) → ℕ)
    (i : Fin (2 * b)) : joined u v (rightIndex i) = v i := by
  rw [joined, dite_eq_right (by simp only [rightIndex]; omega),
    dite_eq_right (by simp only [rightIndex]; omega)]
  congr 1
  exact Fin.ext (by simp [rightIndex])
private theorem joined_bounds {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v)
    (i : Fin (2 * (a + b + 1))) : joined u v i ∈ Finset.Icc 1 (a + b + 1) := by
  simp only [joined]
  split_ifs with h h'
  · simp only [Finset.mem_Icc]; omega
  · have h := Finset.mem_Icc.mp (hu.1 ⟨i.val - 1, by omega⟩)
    simp only [Finset.mem_Icc]; omega
  · have h := Finset.mem_Icc.mp (hv.1 ⟨i.val - (2 * a + 2), by omega⟩)
    simp only [Finset.mem_Icc]; omega
private theorem joined_list {a b : ℕ} (u : Fin (2 * a) → ℕ) (v : Fin (2 * b) → ℕ) :
    List.ofFn (joined u v) = (b + 1) ::
      ((List.ofFn u).map (· + (b + 1)) ++ (b + 1) :: List.ofFn v) := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    simp only [joined]
    split_ifs with h h'
    · rcases h with rfl | rfl
      · simp
      · simp [List.length_ofFn]
    · have h0 : i ≠ 0 := by omega
      cases i with
      | zero => contradiction
      | succ i => simp [List.length_ofFn, show i < 2 * a by omega]
    · have h0 : i ≠ 0 := by omega
      cases i with
      | zero => contradiction
      | succ i =>
        have hge : ¬ i < 2 * a := by omega
        have hne : i - 2 * a ≠ 0 := by omega
        simp [List.getElem_append, List.length_ofFn, hge, List.getElem_cons,
          hne, show i - 2 * a - 1 = i + 1 - (2 * a + 2) by omega]
private theorem joined_count {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v)
    (x : ℕ) (hx : x ∈ Finset.Icc 1 (a + b + 1)) :
    (List.ofFn (joined u v)).count x = 2 := by
  rw [joined_list]
  have hxm := Finset.mem_Icc.mp hx
  have low (hxb : x ≤ b + 1) : ((List.ofFn u).map (· + (b + 1))).count x = 0 := by
    rw [List.count_eq_zero]
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
    have h := Finset.mem_Icc.mp (hu.1 i)
    omega
  by_cases he : x = b + 1
  · subst x
    have hcv : (List.ofFn v).count (b + 1) = 0 := by
      rw [hv.count_ofFn]
      simp
    simp only [List.count_cons, List.count_append]
    rw [low le_rfl, hcv]
    simp
  · by_cases hxb : x ≤ b
    · have hcv := hv.count_ofFn x
      rw [ite_eq_left (Finset.mem_Icc.mpr ⟨hxm.1, hxb⟩)] at hcv
      simp only [List.count_cons, List.count_append]
      rw [low (by omega), hcv]
      simp [Ne.symm he]
    · have hxshift : x = (x - (b + 1)) + (b + 1) := by omega
      have hcu : ((List.ofFn u).map (· + (b + 1))).count x = 2 := by
        rw [hxshift, List.count_map_of_injective (List.ofFn u) (fun z => z + (b + 1))
          (by intro i j hij; dsimp at hij; omega), hu.count_ofFn,
          ite_eq_left (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      have hcv : (List.ofFn v).count x = 0 := by
        rw [hv.count_ofFn, ite_eq_right (by simp only [Finset.mem_Icc]; omega)]
      simp only [List.count_cons, List.count_append]
      rw [hcu, hcv]
      simp [Ne.symm he]
private theorem joined_high {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v)
    (i : Fin (2 * (a + b + 1))) :
    b + 1 < joined u v i ↔ 0 < i.val ∧ i.val < 2 * a + 1 := by
  rw [joined]
  split_ifs with h h'
  · omega
  · have h := Finset.mem_Icc.mp (hu.1 ⟨i.val - 1, by omega⟩)
    omega
  · have h := Finset.mem_Icc.mp (hv.1 ⟨i.val - (2 * a + 2), by omega⟩)
    omega
private theorem joined_low {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v)
    (i : Fin (2 * (a + b + 1))) :
    joined u v i < b + 1 ↔ 2 * a + 2 ≤ i.val := by
  rw [joined]
  split_ifs with h h'
  · omega
  · have h := Finset.mem_Icc.mp (hu.1 ⟨i.val - 1, by omega⟩)
    omega
  · have h := Finset.mem_Icc.mp (hv.1 ⟨i.val - (2 * a + 2), by omega⟩)
    omega
private theorem joined_root {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v)
    (i : Fin (2 * (a + b + 1))) :
    joined u v i = b + 1 ↔ i.val = 0 ∨ i.val = 2 * a + 1 := by
  have hH := joined_high hu hv i
  have hL := joined_low hu hv i
  omega
private theorem joined_stirling {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v) :
    IsStirlingPermutation (a + b + 1) (joined u v) := by
  apply IsStirlingPermutation.of_count_ofFn (joined_bounds hu hv) (joined_count hu hv)
  intro i j k hij hjk he
  rcases lt_trichotomy (joined u v i) (b + 1) with hL | hE | hH
  · have hi := (joined_low hu hv i).mp hL
    have hk := (joined_low hu hv k).mp (he ▸ hL)
    let i' : Fin (2 * b) := ⟨i.val - (2 * a + 2), by omega⟩
    let j' : Fin (2 * b) := ⟨j.val - (2 * a + 2), by omega⟩
    let k' : Fin (2 * b) := ⟨k.val - (2 * a + 2), by omega⟩
    have ei : i = rightIndex i' := Fin.ext (by dsimp [rightIndex, i']; omega)
    have ej : j = rightIndex j' := Fin.ext (by dsimp [rightIndex, j']; omega)
    have ek : k = rightIndex k' := Fin.ext (by dsimp [rightIndex, k']; omega)
    have hij' : i' < j' := by change i'.val < j'.val; dsimp [i', j']; omega
    have hjk' : j' < k' := by change j'.val < k'.val; dsimp [j', k']; omega
    rw [ei, ek, joined_right, joined_right] at he
    rw [ei, ej, joined_right, joined_right]
    exact hv.lt_of_eq_of_between hij' hjk' he
  · have hi := (joined_root hu hv i).mp hE
    have hk := (joined_root hu hv k).mp (he ▸ hE)
    have hJ : 0 < j.val ∧ j.val < 2 * a + 1 := by omega
    rw [hE]
    exact (joined_high hu hv j).mpr hJ
  · have hi := (joined_high hu hv i).mp hH
    have hk := (joined_high hu hv k).mp (he ▸ hH)
    let i' : Fin (2 * a) := ⟨i.val - 1, by omega⟩
    let j' : Fin (2 * a) := ⟨j.val - 1, by omega⟩
    let k' : Fin (2 * a) := ⟨k.val - 1, by omega⟩
    have ei : i = leftIndex i' := Fin.ext (by dsimp [leftIndex, i']; omega)
    have ej : j = leftIndex j' := Fin.ext (by dsimp [leftIndex, j']; omega)
    have ek : k = leftIndex k' := Fin.ext (by dsimp [leftIndex, k']; omega)
    have hij' : i' < j' := by change i'.val < j'.val; dsimp [i', j']; omega
    have hjk' : j' < k' := by change j'.val < k'.val; dsimp [j', k']; omega
    rw [ei, ek, joined_left, joined_left] at he
    rw [ei, ej, joined_left, joined_left]
    have h := hu.lt_of_eq_of_between hij' hjk' (Nat.add_right_cancel he)
    omega

private theorem joined_first_left {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v) (i : Fin (2 * a)) :
    firstOccurrence (joined u v) (leftIndex i) ↔ firstOccurrence u i := by
  have earlier : (∃ j < leftIndex (b := b) i, joined u v j = joined u v (leftIndex i)) ↔
      ∃ j < i, u j = u i := by
    constructor
    · rintro ⟨j, hji, he⟩
      have hh : b + 1 < joined u v j := by
        rw [he, joined_left]
        have h := Finset.mem_Icc.mp (hu.1 i)
        omega
      have hj := (joined_high hu hv j).mp hh
      let j' : Fin (2 * a) := ⟨j.val - 1, by omega⟩
      have ej : j = leftIndex j' := Fin.ext (by dsimp [leftIndex, j']; omega)
      have hval : j.val < i.val + 1 := hji
      have hji' : j' < i := by change j'.val < i.val; dsimp [j']; omega
      rw [ej, joined_left, joined_left] at he
      exact ⟨j', hji', Nat.add_right_cancel he⟩
    · rintro ⟨j, hji, he⟩
      exact ⟨leftIndex j, by change j.val + 1 < i.val + 1; omega,
        by rw [joined_left, joined_left, he]⟩
  exact not_congr earlier
private theorem joined_first_right {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v) (i : Fin (2 * b)) :
    firstOccurrence (joined u v) (rightIndex i) ↔ firstOccurrence v i := by
  have earlier : (∃ j < rightIndex (a := a) i, joined u v j = joined u v (rightIndex i)) ↔
      ∃ j < i, v j = v i := by
    constructor
    · rintro ⟨j, hji, he⟩
      have hh : joined u v j < b + 1 := by
        rw [he, joined_right]
        have h := Finset.mem_Icc.mp (hv.1 i)
        omega
      have hj := (joined_low hu hv j).mp hh
      let j' : Fin (2 * b) := ⟨j.val - (2 * a + 2), by omega⟩
      have ej : j = rightIndex j' := Fin.ext (by dsimp [rightIndex, j']; omega)
      have hval : j.val < 2 * a + 2 + i.val := hji
      have hji' : j' < i := by change j'.val < i.val; dsimp [j']; omega
      rw [ej, joined_right, joined_right] at he
      exact ⟨j', hji', he⟩
    · rintro ⟨j, hji, he⟩
      exact ⟨rightIndex j, by change 2 * a + 2 + j.val < 2 * a + 2 + i.val; omega,
        by rw [joined_right, joined_right, he]⟩
  exact not_congr earlier
private theorem joined_lucky {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v)
    (hlu : (stirlingLuckySet u).card = a) (hlv : (stirlingLuckySet v).card = b) :
    (stirlingLuckySet (joined u v)).card = a + b + 1 := by
  apply (stirlingLuckySet_card_eq_iff _ _ (joined_stirling hu hv)).mpr
  intro i j hi hj hij
  have si : ¬ firstOccurrence (joined u v) i := not_not.mpr hi
  have sj : ¬ firstOccurrence (joined u v) j := not_not.mpr hj
  rcases lt_trichotomy (joined u v i) (b + 1) with hL | hE | hH
  · have hiL := (joined_low hu hv i).mp hL
    have hjL : 2 * a + 2 ≤ j.val := by omega
    let i' : Fin (2 * b) := ⟨i.val - (2 * a + 2), by omega⟩
    let j' : Fin (2 * b) := ⟨j.val - (2 * a + 2), by omega⟩
    have ei : i = rightIndex i' := Fin.ext (by dsimp [rightIndex, i']; omega)
    have ej : j = rightIndex j' := Fin.ext (by dsimp [rightIndex, j']; omega)
    have hij' : i' < j' := by change i'.val < j'.val; dsimp [i', j']; omega
    rw [ei, joined_first_right hu hv] at si
    rw [ej, joined_first_right hu hv] at sj
    rw [ei, ej, joined_right, joined_right]
    exact (stirlingLuckySet_card_eq_iff b v hv).mp hlv i' j'
      (not_not.mp si) (not_not.mp sj) hij'
  · have hiR := (joined_root hu hv i).mp hE
    have hi0 : i.val ≠ 0 := by
      intro h0
      obtain ⟨c, hci, _⟩ := hi
      omega
    have hjL : 2 * a + 2 ≤ j.val := by omega
    rw [hE]
    exact (joined_low hu hv j).mpr hjL
  · have hiH := (joined_high hu hv i).mp hH
    by_cases hjH : j.val < 2 * a + 1
    · let i' : Fin (2 * a) := ⟨i.val - 1, by omega⟩
      let j' : Fin (2 * a) := ⟨j.val - 1, by omega⟩
      have ei : i = leftIndex i' := Fin.ext (by dsimp [leftIndex, i']; omega)
      have ej : j = leftIndex j' := Fin.ext (by dsimp [leftIndex, j']; omega)
      have hij' : i' < j' := by change i'.val < j'.val; dsimp [i', j']; omega
      rw [ei, joined_first_left hu hv] at si
      rw [ej, joined_first_left hu hv] at sj
      rw [ei, ej, joined_left, joined_left]
      have h := (stirlingLuckySet_card_eq_iff a u hu).mp hlu i' j'
        (not_not.mp si) (not_not.mp sj) hij'
      omega
    · have hle : joined u v j ≤ b + 1 := by
        by_contra hn
        have h := (joined_high hu hv j).mp (lt_of_not_ge hn)
        omega
      exact hle.trans_lt hH
private theorem joined_occurrenceWord {a b : ℕ} {u : Fin (2 * a) → ℕ} {v : Fin (2 * b) → ℕ}
    (hu : IsStirlingPermutation a u) (hv : IsStirlingPermutation b v) :
    occurrenceWord (joined u v) (joined_stirling hu hv) =
      (occurrenceWord u hu).nest + occurrenceWord v hv := by
  have left (i : Fin (2 * a)) : occurrenceStep (joined u v) (leftIndex i) = occurrenceStep u i := by
    simp only [occurrenceStep, joined_first_left hu hv]
  have right (i : Fin (2 * b)) :
      occurrenceStep (joined u v) (rightIndex i) = occurrenceStep v i := by
    simp only [occurrenceStep, joined_first_right hu hv]
  have start : occurrenceStep (joined u v) (0 : Fin (2 * (a + b + 1))) = DyckStep.U := by
    rw [occurrenceStep, ite_eq_left]
    rintro ⟨j, hj, _⟩
    exact not_lt_zero hj
  have close : occurrenceStep (joined u v) ⟨2 * a + 1, by omega⟩ = DyckStep.D := by
    rw [occurrenceStep, ite_eq_right]
    apply not_not.mpr
    exact ⟨0, by change 0 < 2 * a + 1; omega,
      by simp [joined]⟩
  apply DyckWord.ext
  change List.ofFn (occurrenceStep (joined u v)) =
    DyckStep.U :: (List.ofFn (occurrenceStep u) ++ [DyckStep.D]) ++ List.ofFn (occurrenceStep v)
  rw [List.cons_append, List.append_assoc, List.singleton_append]
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    simp only [List.length_ofFn] at hi
    rw [List.getElem_ofFn]
    by_cases h0 : i = 0
    · subst i
      simpa using start
    · by_cases hc : i = 2 * a + 1
      · subst i
        simpa [List.length_ofFn] using close
      · by_cases hL : i < 2 * a + 1
        · let j : Fin (2 * a) := ⟨i - 1, by omega⟩
          have he : (⟨i, hi⟩ : Fin (2 * (a + b + 1))) = leftIndex j :=
            Fin.ext (by dsimp [leftIndex, j]; omega)
          rw [he, left]
          cases i with
          | zero => contradiction
          | succ i => simp [List.length_ofFn, show i < 2 * a by omega, j]
        · let j : Fin (2 * b) := ⟨i - (2 * a + 2), by omega⟩
          have he : (⟨i, hi⟩ : Fin (2 * (a + b + 1))) = rightIndex j :=
            Fin.ext (by dsimp [rightIndex, j]; omega)
          rw [he, right]
          cases i with
          | zero => contradiction
          | succ i =>
            simp [List.getElem_append, List.length_ofFn, show ¬ i < 2 * a by omega,
              List.getElem_cons, show i - 2 * a ≠ 0 by omega, j,
              show i - 2 * a - 1 = i + 1 - (2 * a + 2) by omega]
private theorem occurrence_surjective (n : ℕ) (p : DyckWord) (hp : p.semilength = n) :
    ∃ w : Fin (2 * n) → ℕ, ∃ hw : IsStirlingPermutation n w,
      (stirlingLuckySet w).card = n ∧ occurrenceWord w hw = p := by
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    by_cases h0 : p = 0
    · subst p
      have hn : n = 0 := hp.symm.trans DyckWord.semilength_zero
      subst n
      let w : Fin (2 * 0) → ℕ := Fin.elim0
      have hw : IsStirlingPermutation 0 w := by simp [IsStirlingPermutation]
      refine ⟨w, hw, ?_, ?_⟩
      · apply (stirlingLuckySet_card_eq_iff 0 w hw).mpr
        intro i
        exact i.elim0
      · apply DyckWord.ext
        rfl
    · let a := p.insidePart.semilength
      let b := p.outsidePart.semilength
      have ha : a < n := hp ▸ DyckWord.semilength_insidePart_lt h0
      have hb : b < n := hp ▸ DyckWord.semilength_outsidePart_lt h0
      obtain ⟨u, hu, hlu, eu⟩ := ih a ha p.insidePart rfl
      obtain ⟨v, hv, hlv, ev⟩ := ih b hb p.outsidePart rfl
      have hn : a + b + 1 = n :=
        (DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one h0).trans hp
      clear hp
      subst n
      refine ⟨joined u v, joined_stirling hu hv, joined_lucky hu hv hlu hlv, ?_⟩
      rw [joined_occurrenceWord hu hv, eu, ev]
      exact DyckWord.nest_insidePart_add_outsidePart h0
private def occurrenceMap (n : ℕ) :
    {w : Fin (2 * n) → ℕ // IsStirlingPermutation n w ∧ (stirlingLuckySet w).card = n} →
      {p : DyckWord // p.semilength = n} :=
  fun w => ⟨occurrenceWord w.val w.property.1, occurrenceWord_semilength w.property.1⟩
private theorem occurrenceMap_bijective (n : ℕ) : Function.Bijective (occurrenceMap n) := by
  constructor
  · intro w w' he
    apply Subtype.ext
    apply occurrence_injective w.property.1 w.property.2 w'.property.1 w'.property.2
    have hlists := congrArg (fun p : {p : DyckWord // p.semilength = n} => p.val.toList) he
    have hsteps := List.ofFn_injective hlists
    intro i
    have h := congrFun hsteps i
    by_cases hi : firstOccurrence w.val i <;> by_cases hi' : firstOccurrence w'.val i <;>
      simp [occurrenceStep, hi, hi'] at h ⊢
  · intro p
    obtain ⟨w, hw, hl, he⟩ := occurrence_surjective n p.val p.property
    exact ⟨⟨w, hw, hl⟩, Subtype.ext he⟩
/-- **Extremely lucky Stirling permutations and Dyck words.** For every natural number $n$, there
is a bijection between the Stirling permutations $w$ of order $n$ that are extremely lucky, that
is, whose set $\mathrm{Lucky}(w)$ of lucky cars has exactly $n$ elements, and the Dyck words of
semilength $n$ (valid parenthesizations of $n$ pairs of parentheses).

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Theorem 2.12 (`jis-2024-24.6.7-thm-18`). -/
public theorem extremely_lucky_stirling_equiv_dyckWord (n : ℕ) :
    Nonempty ({w : Fin (2 * n) → ℕ // IsStirlingPermutation n w ∧ (stirlingLuckySet w).card = n} ≃
      {p : DyckWord // p.semilength = n})
    := by
  exact ⟨Equiv.ofBijective (occurrenceMap n) (occurrenceMap_bijective n)⟩


end

end MetaMathlibExt

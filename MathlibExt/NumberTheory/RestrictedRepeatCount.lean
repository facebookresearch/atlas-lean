/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.RingTheory.PowerSeries.Inverse

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Words with restricted repeating letters

We classify nonempty legal words according to whether the last letter is the
most recent repeated letter, differs from it, or precedes any repetition.
Removing the last letter gives the permitted extensions in each class. The
resulting three recurrences give the generating function in Sela Fried,
*Proofs of Several Conjectures From the OEIS*, Journal of Integer Sequences 28 (2025),
Article 25.4.3, Theorem 4.
-/

set_option autoImplicit false

namespace MathlibExt.NumberTheory.OeisConjecturesWanted

@[expose] public section

/-- The number `f_k(n)` of words `w` of length `n` over
a `k`-letter alphabet in which no repeating letter
equals the previous repeating letter: whenever
`w_i = w_{i+1} = w_j = w_{j+1}` with `i < j`, some
`i < m < j` has `w_m = w_{m+1} ≠ w_i` (positions
`0`-based).

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 3.2. -/
def restrictedRepeatCount (k n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin k)).filter (fun w =>
    ∀ i j : Fin n, ∀ hi : (i : ℕ) + 1 < n, ∀ hj : (j : ℕ) + 1 < n,
      i < j → w i = w ⟨(i : ℕ) + 1, hi⟩ → w j = w i →
        w ⟨(j : ℕ) + 1, hj⟩ = w i →
        ∃ m : Fin n, ∃ hm : (m : ℕ) + 1 < n, i < m ∧ m < j ∧
          w m = w ⟨(m : ℕ) + 1, hm⟩ ∧ w m ≠ w i)).card

/-- Over two letters, `f_2(3) = 6`: of the `8` words,
`111` and `222` are illegal.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Section 3.2. -/
theorem restrictedRepeatCount_two_three : restrictedRepeatCount 2 3 = 6 := by
  decide +kernel

end

private abbrev appendLetter {n k : ℕ} (u : Fin n → Fin k) (b : Fin k) : Fin (n + 1) → Fin k :=
  Fin.snoc (α := fun _ ↦ Fin k) u b

private theorem appendLetter_castSucc {n k : ℕ} (w : Fin n → Fin k) (a : Fin k) (i : Fin n) :
    appendLetter w a i.castSucc = w i :=
  @Fin.snoc_castSucc n (fun _ ↦ Fin k) a w i

private theorem appendLetter_last {n k : ℕ} (w : Fin n → Fin k) (a : Fin k) :
    appendLetter w a (Fin.last n) = a :=
  @Fin.snoc_last n (fun _ ↦ Fin k) a w

private abbrev repeatsAt {n k : ℕ} (w : Fin (n + 1) → Fin k) (i : Fin n) : Prop :=
  w i.castSucc = w i.succ

private def legal {n k : ℕ} (w : Fin (n + 1) → Fin k) : Prop :=
  ∀ i j : Fin n, i < j → repeatsAt w i → repeatsAt w j → w i.castSucc = w j.castSucc →
    ∃ m : Fin n, i < m ∧ m < j ∧ repeatsAt w m ∧ w m.castSucc ≠ w i.castSucc

private noncomputable instance {n k : ℕ} (w : Fin (n + 1) → Fin k) : Decidable (legal w) :=
  Classical.propDecidable _

private def lastRepeat {k : ℕ} : (n : ℕ) → (Fin (n + 1) → Fin k) → Option (Fin k)
  | 0, _ => none
  | n + 1, w =>
    if repeatsAt w (Fin.last n) then some (w (Fin.last n).castSucc)
    else lastRepeat n (Fin.init w)

private theorem repeatsAt_snoc_castSucc {n k : ℕ} (w : Fin (n + 1) → Fin k)
    (a : Fin k) (i : Fin n) : repeatsAt (appendLetter w a) i.castSucc ↔ repeatsAt w i := by
  change appendLetter w a i.castSucc.castSucc = appendLetter w a i.castSucc.succ ↔ _
  rw [Fin.succ_castSucc, appendLetter_castSucc, appendLetter_castSucc]

private theorem snoc_last_succ {n k : ℕ} (w : Fin (n + 1) → Fin k) (a : Fin k) :
    appendLetter w a (Fin.last n).succ = a := by
  have h : (Fin.last n).succ = Fin.last (n + 1) := by ext; rfl
  rw [h, appendLetter_last]

private theorem repeatsAt_snoc_last {n k : ℕ} (w : Fin (n + 1) → Fin k) (a : Fin k) :
    repeatsAt (appendLetter w a) (Fin.last n) ↔ w (Fin.last n) = a := by
  change appendLetter w a (Fin.last n).castSucc = appendLetter w a (Fin.last n).succ ↔ _
  rw [appendLetter_castSucc, snoc_last_succ]

private theorem lastRepeat_snoc {n k : ℕ} (w : Fin (n + 1) → Fin k) (a : Fin k) :
    lastRepeat (n + 1) (appendLetter w a) =
      if w (Fin.last n) = a then some (w (Fin.last n)) else lastRepeat n w := by
  by_cases h : w (Fin.last n) = a
  · rw [lastRepeat, ite_eq_left ((repeatsAt_snoc_last w a).2 h), ite_eq_left h,
      appendLetter_castSucc]
  · have hn : ¬ repeatsAt (appendLetter w a) (Fin.last n) := h ∘ (repeatsAt_snoc_last w a).1
    rw [lastRepeat, ite_eq_right hn, ite_eq_right h, Fin.init_snoc]

private theorem lastRepeat_some_iff {n k : ℕ} (w : Fin (n + 1) → Fin k) (a : Fin k) :
    lastRepeat n w = some a ↔
      ∃ i : Fin n, repeatsAt w i ∧ w i.castSucc = a ∧ ∀ j : Fin n, i < j → ¬ repeatsAt w j := by
  induction n with
  | zero => simp [lastRepeat]
  | succ n ih =>
    refine Fin.snocCases (fun u x ↦ ?_) w
    rw [lastRepeat_snoc]
    by_cases same : u (Fin.last n) = x
    · rw [ite_eq_left same]
      constructor
      · intro h
        refine ⟨Fin.last n, (repeatsAt_snoc_last u x).2 same, ?_, ?_⟩
        · simpa only [appendLetter_castSucc] using Option.some.inj h
        · intro j hj
          exact False.elim (not_lt_of_ge (Fin.le_last j) hj)
      · rintro ⟨i, _, ha, latest⟩
        have ei : i = Fin.last n := by
          by_contra hn
          exact latest (Fin.last n) (Fin.val_lt_last hn) ((repeatsAt_snoc_last u x).2 same)
        subst i
        have ea : u (Fin.last n) = a := by
          simpa only [Fin.snoc_castSucc] using ha
        exact congrArg some ea
    · rw [ite_eq_right same, ih]
      constructor
      · rintro ⟨i, hi, ha, latest⟩
        refine ⟨i.castSucc, (repeatsAt_snoc_castSucc u x i).2 hi, ?_, ?_⟩
        · simpa only [Fin.snoc_castSucc] using ha
        · intro j
          refine Fin.lastCases ?_ (fun j ↦ ?_) j
          · intro _ hj
            exact same ((repeatsAt_snoc_last u x).1 hj)
          · intro hj hr
            exact latest j hj ((repeatsAt_snoc_castSucc u x j).1 hr)
      · rintro ⟨i, hi, ha, latest⟩
        have hn : i ≠ Fin.last n := by
          intro e
          exact same ((repeatsAt_snoc_last u x).1 (e ▸ hi))
        obtain ⟨j, rfl⟩ : ∃ j : Fin n, j.castSucc = i := ⟨⟨i.val, Fin.val_lt_last hn⟩, Fin.ext rfl⟩
        refine ⟨j, (repeatsAt_snoc_castSucc u x j).1 hi, ?_, ?_⟩
        · simpa only [appendLetter_castSucc] using ha
        · intro l hl hr
          exact latest l.castSucc hl ((repeatsAt_snoc_castSucc u x l).2 hr)

private theorem lastRepeat_none_iff {n k : ℕ} (w : Fin (n + 1) → Fin k) :
    lastRepeat n w = none ↔ ∀ i : Fin n, ¬ repeatsAt w i := by
  induction n with
  | zero => simp [lastRepeat]
  | succ n ih =>
    refine Fin.snocCases (fun u x ↦ ?_) w
    rw [lastRepeat_snoc]
    by_cases same : u (Fin.last n) = x
    · rw [ite_eq_left same]
      constructor
      · intro h
        cases h
      · intro h
        exact False.elim (h (Fin.last n) ((repeatsAt_snoc_last u x).2 same))
    · rw [ite_eq_right same, ih]
      constructor
      · intro h j
        refine Fin.lastCases ?_ (fun j ↦ ?_) j
        · exact fun r ↦ same ((repeatsAt_snoc_last u x).1 r)
        · exact fun r ↦ h j ((repeatsAt_snoc_castSucc u x j).1 r)
      · intro h j r
        exact h j.castSucc ((repeatsAt_snoc_castSucc u x j).2 r)

private theorem legal_snoc {n k : ℕ} (w : Fin (n + 1) → Fin k) (a : Fin k) :
    legal (appendLetter w a) ↔
      legal w ∧ (w (Fin.last n) = a → lastRepeat n w ≠ some a) := by
  constructor
  · intro hw
    constructor
    · intro i j hij hi hj he
      obtain ⟨m, him, hmj, hr, hne⟩ := hw i.castSucc j.castSucc hij
        ((repeatsAt_snoc_castSucc w a i).2 hi) ((repeatsAt_snoc_castSucc w a j).2 hj)
        (by simpa only [appendLetter_castSucc] using he)
      have hm : (m : ℕ) < n := lt_trans hmj j.isLt
      obtain ⟨l, rfl⟩ : ∃ l : Fin n, l.castSucc = m := ⟨⟨m.val, hm⟩, Fin.ext rfl⟩
      exact ⟨l, him, hmj, (repeatsAt_snoc_castSucc w a l).1 hr,
        by simpa only [appendLetter_castSucc] using hne⟩
    · intro ha hl
      obtain ⟨i, hi, hia, latest⟩ := (lastRepeat_some_iff w a).mp hl
      obtain ⟨m, him, hmj, hr, _⟩ := hw i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
        ((repeatsAt_snoc_castSucc w a i).2 hi) ((repeatsAt_snoc_last w a).2 ha)
        (by simpa only [appendLetter_castSucc] using hia.trans ha.symm)
      obtain ⟨l, rfl⟩ : ∃ l : Fin n, l.castSucc = m := ⟨⟨m.val, hmj⟩, Fin.ext rfl⟩
      exact latest l him ((repeatsAt_snoc_castSucc w a l).1 hr)
  · rintro ⟨hw, extend⟩ i j hij hi hj he
    have hin : (i : ℕ) < n := lt_of_lt_of_le hij (Fin.le_last j)
    obtain ⟨l, rfl⟩ : ∃ l : Fin n, l.castSucc = i := ⟨⟨i.val, hin⟩, Fin.ext rfl⟩
    refine Fin.lastCases (motive := fun j ↦ l.castSucc < j → repeatsAt (appendLetter w a) j →
      appendLetter w a l.castSucc.castSucc = appendLetter w a j.castSucc →
      ∃ m : Fin (n + 1), l.castSucc < m ∧ m < j ∧ repeatsAt (appendLetter w a) m ∧
        appendLetter w a m.castSucc ≠ appendLetter w a l.castSucc.castSucc)
      ?_ (fun j ↦ ?_) j hij hj he
    · intro _ hj he
      have ha := (repeatsAt_snoc_last w a).1 hj
      have hla : w l.castSucc = a := (by simpa only [appendLetter_castSucc] using he :
        w l.castSucc = w (Fin.last n)).trans ha
      have hl := (repeatsAt_snoc_castSucc w a l).1 hi
      cases ee : lastRepeat n w with
      | none => exact False.elim (((lastRepeat_none_iff w).1 ee) l hl)
      | some x =>
        obtain ⟨p, hp, hpx, latest⟩ := (lastRepeat_some_iff w x).1 ee
        have hxa : x ≠ a := fun e ↦ extend ha (e ▸ ee)
        have hpne : w p.castSucc ≠ w l.castSucc := fun e ↦ hxa (hpx.symm.trans (e.trans hla))
        have hlp : l < p := by
          rcases lt_trichotomy l p with h | h | h
          · exact h
          · exact False.elim (hpne (congrArg (fun i : Fin n ↦ w i.castSucc) h.symm))
          · exact False.elim (latest l h hl)
        exact ⟨p.castSucc, hlp, Fin.castSucc_lt_last p, (repeatsAt_snoc_castSucc w a p).2 hp,
          by simpa only [appendLetter_castSucc] using hpne⟩
    · intro hij hj he
      obtain ⟨p, hlp, hpj, hp, hpne⟩ := hw l j hij
        ((repeatsAt_snoc_castSucc w a l).1 hi) ((repeatsAt_snoc_castSucc w a j).1 hj)
        (by simpa only [appendLetter_castSucc] using he)
      exact ⟨p.castSucc, hlp, hpj, (repeatsAt_snoc_castSucc w a p).2 hp,
        by simpa only [appendLetter_castSucc] using hpne⟩

-- Filter over repeat-start indices rather than over all letter indices with guards.
private theorem legal_iff_indexed {n k : ℕ} (w : Fin (n + 1) → Fin k) : legal w ↔
    ∀ i j : Fin (n + 1), ∀ hi : (i : ℕ) + 1 < n + 1, ∀ hj : (j : ℕ) + 1 < n + 1,
      i < j → w i = w ⟨(i : ℕ) + 1, hi⟩ → w j = w i →
        w ⟨(j : ℕ) + 1, hj⟩ = w i →
        ∃ m : Fin (n + 1), ∃ hm : (m : ℕ) + 1 < n + 1, i < m ∧ m < j ∧
          w m = w ⟨(m : ℕ) + 1, hm⟩ ∧ w m ≠ w i := by
  constructor
  · intro h i j hi hj hij hri he hrj
    obtain ⟨i, rfl⟩ : ∃ l : Fin n, l.castSucc = i := ⟨⟨i.val, by omega⟩, Fin.ext rfl⟩
    obtain ⟨j, rfl⟩ : ∃ l : Fin n, l.castSucc = j := ⟨⟨j.val, by omega⟩, Fin.ext rfl⟩
    have hri' : repeatsAt w i := hri
    have hrj' : repeatsAt w j := he.trans hrj.symm
    obtain ⟨m, hm₁, hm₂, hr, hm₃⟩ := h i j hij hri' hrj' he.symm
    exact ⟨m.castSucc, by exact Nat.succ_lt_succ m.isLt, hm₁, hm₂, hr, hm₃⟩
  · intro h i j hij hi hj he
    obtain ⟨m, hm, him, hmj, hmr, hn⟩ := h i.castSucc j.castSucc
      (Nat.succ_lt_succ i.isLt) (Nat.succ_lt_succ j.isLt) hij hi he.symm (hj.symm.trans he.symm)
    obtain ⟨m, rfl⟩ : ∃ l : Fin n, l.castSucc = m := ⟨⟨m.val, by omega⟩, Fin.ext rfl⟩
    exact ⟨m, him, hmj, hmr, hn⟩

open Finset

-- Class 0 has no repeated letter. In class 1 the last letter is the most recent repeat,
-- and in class 2 it is different from the most recent repeat.
private def repeatClass {n k : ℕ} (w : Fin (n + 1) → Fin k) : Fin 3 :=
  if lastRepeat n w = none then 0
  else if lastRepeat n w = some (w (Fin.last n)) then 1 else 2

private theorem repeatClass_snoc {n k : ℕ} (w : Fin (n + 1) → Fin k) (a : Fin k) :
    repeatClass (appendLetter w a) =
      if w (Fin.last n) = a then 1
      else if lastRepeat n w = none then 0
      else if lastRepeat n w = some a then 1 else 2 := by
  by_cases same : w (Fin.last n) = a <;>
    simp [repeatClass, lastRepeat_snoc, same]

private abbrev accepts {n k : ℕ} (w : Fin (n + 1) → Fin k) (a : Fin k) : Prop :=
  w (Fin.last n) = a → lastRepeat n w ≠ some a

private def choices {n k : ℕ} (w : Fin (n + 1) → Fin k) (r : Fin 3) : Finset (Fin k) :=
  univ.filter fun a ↦ accepts w a ∧ repeatClass (appendLetter w a) = r

private noncomputable def legalWords (k n : ℕ) : Finset (Fin (n + 1) → Fin k) := univ.filter legal

private noncomputable def classCount (k n : ℕ) (r : Fin 3) : ℕ :=
  ((legalWords k n).filter fun w ↦ repeatClass w = r).card

private theorem classCount_total (k n : ℕ) :
    (legalWords k n).card = classCount k n 0 + classCount k n 1 + classCount k n 2 := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := legalWords k n) (t := (univ : Finset (Fin 3))) (f := repeatClass)
    (fun _ _ ↦ mem_univ _)
  simpa only [classCount, Fin.sum_univ_three, add_assoc] using h

private theorem appendLetter_init {n k : ℕ} (w : Fin (n + 1) → Fin k) :
    appendLetter (Fin.init w) (w (Fin.last n)) = w :=
  @Fin.snoc_init_self n (fun _ ↦ Fin k) w

-- Taking the last letter off a word gives its previous legal word and one allowed choice.
private theorem classCount_succ (k n : ℕ) (r : Fin 3) :
    classCount k (n + 1) r = ∑ w ∈ legalWords k n, (choices w r).card := by
  calc
    _ = ((legalWords k n).sigma fun w ↦ choices w r).card := by
      unfold classCount
      refine Finset.card_bij (fun w _ ↦ ⟨Fin.init w, w (Fin.last (n + 1))⟩) ?_ ?_ ?_
      · intro w hw
        have hw₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2
        have hw₂ := (Finset.mem_filter.mp hw).2
        have h := (legal_snoc (Fin.init w) (w (Fin.last (n + 1)))).1
          (by rw [appendLetter_init]; exact hw₁)
        refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _, h.1⟩,
          Finset.mem_filter.mpr ⟨mem_univ _, h.2, ?_⟩⟩
        change repeatClass (appendLetter (Fin.init w) (w (Fin.last (n + 1)))) = r
        rwa [appendLetter_init]
      · intro w _ v _ e
        have h := congrArg (fun s : Σ _ : Fin (n + 1) → Fin k, Fin k ↦ appendLetter s.1 s.2) e
        simpa only [appendLetter_init] using h
      · rintro ⟨w, a⟩ hw
        obtain ⟨hw, ha⟩ := Finset.mem_sigma.mp hw
        have hw₁ := (Finset.mem_filter.mp hw).2
        have ha₁ := (Finset.mem_filter.mp ha).2
        exact ⟨appendLetter w a,
          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨mem_univ _,
            (legal_snoc w a).2 ⟨hw₁, ha₁.1⟩⟩, ha₁.2⟩,
          by simp [appendLetter]⟩
    _ = _ := Finset.card_sigma _ _

private theorem choice_sets_none {n k : ℕ} (w : Fin (n + 1) → Fin k)
    (h : lastRepeat n w = none) :
    choices w 0 = univ.erase (w (Fin.last n)) ∧ choices w 1 = {w (Fin.last n)} ∧
      choices w 2 = ∅ := by
  refine ⟨?_, ?_, ?_⟩ <;> ext a <;> by_cases ha : w (Fin.last n) = a <;>
    simp [choices, repeatClass_snoc, h, ha,
      show (a = w (Fin.last n)) ↔ w (Fin.last n) = a from eq_comm]

private theorem choice_sets_same {n k : ℕ} (w : Fin (n + 1) → Fin k)
    (h : lastRepeat n w = some (w (Fin.last n))) :
    choices w 0 = ∅ ∧ choices w 1 = ∅ ∧ choices w 2 = univ.erase (w (Fin.last n)) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext a <;> by_cases ha : w (Fin.last n) = a <;>
    simp [choices, repeatClass_snoc, h, ha,
      show (a = w (Fin.last n)) ↔ w (Fin.last n) = a from eq_comm]

private theorem choice_sets_other {n k : ℕ} (w : Fin (n + 1) → Fin k) (y : Fin k)
    (h : lastRepeat n w = some y) (hy : w (Fin.last n) ≠ y) :
    choices w 0 = ∅ ∧ choices w 1 = {w (Fin.last n), y} ∧
      choices w 2 = (univ.erase (w (Fin.last n))).erase y := by
  refine ⟨?_, ?_, ?_⟩ <;> ext a <;> by_cases h₁ : w (Fin.last n) = a <;>
    by_cases h₂ : y = a <;>
    simp_all [choices, repeatClass_snoc,
      show (a = w (Fin.last n)) ↔ w (Fin.last n) = a from eq_comm,
      show (a = y) ↔ y = a from eq_comm]

private theorem choice_counts {n k : ℕ} (w : Fin (n + 1) → Fin k) :
    (choices w 0).card = (if repeatClass w = 0 then k - 1 else 0) ∧
    (choices w 1).card = (if repeatClass w = 0 then 1 else if repeatClass w = 1 then 0 else 2) ∧
    (choices w 2).card = (if repeatClass w = 0 then 0
      else if repeatClass w = 1 then k - 1 else k - 2) := by
  have erase (x : Fin k) : (univ.erase x).card = k - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  cases h : lastRepeat n w with
  | none =>
    obtain ⟨h₀, h₁, h₂⟩ := choice_sets_none w h
    simp [h₀, h₁, h₂, repeatClass, h, erase]
  | some y =>
    by_cases hy : w (Fin.last n) = y
    · rw [← hy] at h
      obtain ⟨h₀, h₁, h₂⟩ := choice_sets_same w h
      simp [h₀, h₁, h₂, repeatClass, h, erase]
    · obtain ⟨h₀, h₁, h₂⟩ := choice_sets_other w y h hy
      have hmem : y ∈ univ.erase (w (Fin.last n)) := Finset.mem_erase.mpr ⟨Ne.symm hy, mem_univ _⟩
      have he : ((univ.erase (w (Fin.last n))).erase y).card = k - 2 := by
        rw [Finset.card_erase_of_mem hmem, erase]
        omega
      simp [h₀, h₁, h₂, repeatClass, h, Ne.symm hy, Finset.card_pair hy, he]

private theorem sum_if_class {n k : ℕ} (v : Finset (Fin (n + 1) → Fin k)) (r : Fin 3)
    (a : ℕ) : (∑ w ∈ v, if repeatClass w = r then a else 0) =
      a * (v.filter fun w ↦ repeatClass w = r).card := by
  rw [← Finset.sum_filter]
  simp [Nat.mul_comm]

private theorem classCount_step (k n : ℕ) :
    classCount k (n + 1) 0 = (k - 1) * classCount k n 0 ∧
    classCount k (n + 1) 1 = classCount k n 0 + 2 * classCount k n 2 ∧
    classCount k (n + 1) 2 = (k - 1) * classCount k n 1 + (k - 2) * classCount k n 2 := by
  have card₀ (v : Fin (n + 1) → Fin k) := (choice_counts v).1
  have card₁ (v : Fin (n + 1) → Fin k) := (choice_counts v).2.1
  have card₂ (v : Fin (n + 1) → Fin k) := (choice_counts v).2.2
  have split₁ (r : Fin 3) : (if r = 0 then 1 else if r = 1 then 0 else 2) =
      (if r = 0 then 1 else 0) + (if r = 2 then 2 else 0) := by
    fin_cases r <;> decide
  have split₂ (r : Fin 3) : (if r = 0 then 0 else if r = 1 then k - 1 else k - 2) =
      (if r = 1 then k - 1 else 0) + (if r = 2 then k - 2 else 0) := by
    fin_cases r <;> simp
  constructor
  · rw [classCount_succ]
    simp only [card₀, sum_if_class, classCount]
  constructor
  · rw [classCount_succ]
    simp only [card₁, split₁, Finset.sum_add_distrib, sum_if_class, classCount, one_mul]
  · rw [classCount_succ]
    simp only [card₂, split₂, Finset.sum_add_distrib, sum_if_class, classCount]

private theorem classCount_start (k : ℕ) :
    classCount k 0 0 = k ∧ classCount k 0 1 = 0 ∧ classCount k 0 2 = 0 := by
  have mode (w : Fin (0 + 1) → Fin k) : repeatClass w = 0 := by simp [repeatClass, lastRepeat]
  have all : legalWords k 0 = univ := by ext w; simp [legalWords, legal]
  simp [classCount, all, mode]

private theorem classCount_pos_alphabet {k n : ℕ} {r : Fin 3} (h : 0 < classCount k n r) :
    1 ≤ k := by
  obtain ⟨w, _⟩ := Finset.card_pos.mp h
  exact Nat.succ_le_of_lt (Nat.zero_le _ |>.trans_lt (w (Fin.last n)).isLt)

private theorem classCount_pos_two_letters {k n : ℕ} (h : 0 < classCount k n 2) : 2 ≤ k := by
  obtain ⟨w, hw⟩ := Finset.card_pos.mp h
  have mode := (Finset.mem_filter.mp hw).2
  cases hr : lastRepeat n w with
  | none => simp [repeatClass, hr] at mode
  | some y =>
    have he : w (Fin.last n) ≠ y := by
      intro e
      simp [repeatClass, hr, e] at mode
    have hc := Finset.card_le_card (Finset.subset_univ ({w (Fin.last n), y} : Finset (Fin k)))
    simpa [Finset.card_pair he] using hc

private theorem cast_count_mul_sub (k j c : ℕ) (h : 0 < c → j ≤ k) :
    (((k - j) * c : ℕ) : ℚ) = ((k : ℚ) - (j : ℚ)) * (c : ℚ) := by
  cases c with
  | zero => simp
  | succ c => rw [Nat.cast_mul, Nat.cast_sub (h (Nat.succ_pos c))]

private theorem classCount_rat_step (k n : ℕ) :
    (classCount k (n + 1) 0 : ℚ) = ((k : ℚ) - 1) * classCount k n 0 ∧
    (classCount k (n + 1) 1 : ℚ) = classCount k n 0 + 2 * classCount k n 2 ∧
    (classCount k (n + 1) 2 : ℚ) = ((k : ℚ) - 1) * classCount k n 1 +
      ((k : ℚ) - 2) * classCount k n 2 := by
  obtain ⟨h₀, h₁, h₂⟩ := classCount_step k n
  refine ⟨?_, ?_, ?_⟩
  · simp only [h₀, cast_count_mul_sub k 1 (classCount k n 0) classCount_pos_alphabet,
      Nat.cast_one]
  · exact_mod_cast h₁
  · simp only [h₂, Nat.cast_add, cast_count_mul_sub k 1 (classCount k n 1) classCount_pos_alphabet,
      cast_count_mul_sub k 2 (classCount k n 2) classCount_pos_two_letters,
      Nat.cast_one, Nat.cast_ofNat]

open PowerSeries

-- Three classes for nonempty words: no repeat, last letter equals the most recent repeat,
-- and last letter differs from the most recent repeat.
private theorem generatingSeries_of_counts (k : ℕ) (f a b c : ℕ → ℚ)
    (hf₀ : f 0 = 1) (ha₀ : a 0 = k) (hb₀ : b 0 = 0) (hc₀ : c 0 = 0)
    (hf : ∀ n, f (n + 1) = a n + b n + c n)
    (ha : ∀ n, a (n + 1) = ((k : ℚ) - 1) * a n)
    (hb : ∀ n, b (n + 1) = a n + 2 * c n)
    (hc : ∀ n, c (n + 1) = ((k : ℚ) - 1) * b n + ((k : ℚ) - 2) * c n) :
    mk f = -(C ((k : ℚ) - 2) * X ^ 3 + C (2 * ((k : ℚ) - 2)) * X ^ 2 +
          C ((k : ℚ) - 3) * X - 1) *
        (C (2 * ((k : ℚ) - 1) ^ 2) * X ^ 3 +
          C (((k : ℚ) - 1) * ((k : ℚ) - 4)) * X ^ 2 + C (3 - 2 * (k : ℚ)) * X + 1)⁻¹ := by
  let A := mk a
  let B := mk b
  let D := mk c
  let K : PowerSeries ℚ := C (k : ℚ)
  have hK (n : ℕ) : coeff (n + 1) K = 0 := by
    change coeff (n + 1) (C (k : ℚ)) = 0
    rw [coeff_C, ite_eq_right (Nat.succ_ne_zero n)]
  have hA : A = K + X * ((K - 1) * A) := by
    ext (_ | n)
    · simp [A, K, ha₀]
    · simp only [map_add, hK, zero_add, coeff_succ_X_mul]
      simpa [A, K, sub_mul, coeff_C_mul] using ha n
  have hB : B = X * (A + 2 * D) := by
    ext (_ | n)
    · simp [B, hb₀]
    · simpa [A, B, D] using hb n
  have hD : D = X * ((K - 1) * B + (K - 2) * D) := by
    ext (_ | n)
    · simp [D, hc₀]
    · simpa [B, D, K, sub_mul, coeff_C_mul, sub_mul] using hc n
  have hF : mk f = 1 + X * (A + B + D) := by
    ext (_ | n)
    · simp [hf₀]
    · simpa [A, B, D, coeff_one, Nat.succ_ne_zero] using hf n
  let L : PowerSeries ℚ := 1 - (K - 1) * X
  let N : PowerSeries ℚ := 1 - (K - 2) * X - 2 * (K - 1) * X ^ 2
  let U : PowerSeries ℚ := 1 + (3 - K) * X + (3 - 2 * K) * X ^ 2
  let Q : PowerSeries ℚ :=
    2 * (K - 1) ^ 2 * X ^ 3 + (K - 1) * (K - 4) * X ^ 2 + (3 - 2 * K) * X + 1
  let P : PowerSeries ℚ := -((K - 2) * X ^ 3 + 2 * (K - 2) * X ^ 2 + (K - 3) * X - 1)
  have hLA : L * A = K := by
    dsimp only [L]
    linear_combination hA
  have hND : N * D = (K - 1) * X ^ 2 * A := by
    dsimp only [N]
    linear_combination hD + (K - 1) * X * hB
  have hU : U = (1 + X) * N + (2 * X + 1) * (K - 1) * X ^ 2 := by
    dsimp only [U, N]
    ring
  have hsum : N * (A + B + D) = U * A := by
    rw [hU]
    linear_combination N * hB + (2 * X + 1) * hND
  have hQ : Q = L * N := by
    dsimp only [Q, L, N]
    ring
  have hweighted : Q * (A + B + D) = U * K := by
    rw [hQ, mul_assoc, hsum, ← mul_left_comm, hLA]
  have hproduct : mk f * Q = P := calc
    mk f * Q = Q + X * (Q * (A + B + D)) := by rw [hF]; ring
    _ = Q + X * (U * K) := by rw [hweighted]
    _ = P := by dsimp only [P, Q, U]; ring
  have hQ₀ : constantCoeff Q ≠ 0 := by simp [Q]
  have hquot := (PowerSeries.eq_mul_inv_iff_mul_eq hQ₀).mpr hproduct
  simpa only [P, Q, K, map_sub, map_mul, map_pow, map_ofNat, map_one] using hquot

/-- **Theorem 4**: the generating function of `f_k(n)`
is
`F_k(x) = -((k-2)x^3 + 2(k-2)x^2 + (k-3)x - 1) /
  (2(k-1)^2 x^3 + (k-1)(k-4)x^2 + (3-2k)x + 1)`.
The paper indexes the sequence from `n ≥ 1`; the
constant term `1` of `F_k` is `f_k(0)` (the empty word),
so the identity holds from `n = 0`.

Source: Sela Fried, "Proofs of Several Conjectures From
the OEIS", Journal of Integer Sequences 28 (2025),
Article 25.4.3, Theorem 4. -/
public theorem restrictedRepeatCount_genFun (k : ℕ) :
    PowerSeries.mk (fun n => (restrictedRepeatCount k n : ℚ)) =
      -(PowerSeries.C ((k : ℚ) - 2) * PowerSeries.X ^ 3 +
          PowerSeries.C (2 * ((k : ℚ) - 2)) * PowerSeries.X ^ 2 +
          PowerSeries.C ((k : ℚ) - 3) * PowerSeries.X - 1) *
        (PowerSeries.C (2 * ((k : ℚ) - 1) ^ 2) * PowerSeries.X ^ 3 +
          PowerSeries.C (((k : ℚ) - 1) * ((k : ℚ) - 4)) * PowerSeries.X ^ 2 +
          PowerSeries.C (3 - 2 * (k : ℚ)) * PowerSeries.X + 1)⁻¹ := by
  refine generatingSeries_of_counts k (fun n ↦ (restrictedRepeatCount k n : ℚ))
    (fun n ↦ (classCount k n 0 : ℚ)) (fun n ↦ (classCount k n 1 : ℚ))
    (fun n ↦ (classCount k n 2 : ℚ)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h : restrictedRepeatCount k 0 = 1 := by
      simp [restrictedRepeatCount]
    exact_mod_cast h
  · exact_mod_cast (classCount_start k).1
  · exact_mod_cast (classCount_start k).2.1
  · exact_mod_cast (classCount_start k).2.2
  · intro n
    have he : restrictedRepeatCount k (n + 1) = (legalWords k n).card := by
      unfold restrictedRepeatCount legalWords
      apply congrArg Finset.card
      exact Finset.filter_congr fun w _ ↦ (legal_iff_indexed w).symm
    exact_mod_cast he.trans (classCount_total k n)
  · intro n; exact (classCount_rat_step k n).1
  · intro n; exact (classCount_rat_step k n).2.1
  · intro n; exact (classCount_rat_step k n).2.2

end MathlibExt.NumberTheory.OeisConjecturesWanted

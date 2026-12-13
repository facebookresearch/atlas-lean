/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesPaddedPaths
public import MathlibExt.Combinatorics.FineNumber
import all MathlibExt.Combinatorics.Enumerative.AscendingNaplesPath
import all MathlibExt.Combinatorics.Enumerative.AscendingNaplesPaddedPaths
import all MathlibExt.Combinatorics.Enumerative.DescendingNaplesPaddedDyckWord
import all MathlibExt.Combinatorics.Enumerative.NondecreasingDyckSubwords
import MathlibExt.Combinatorics.Enumerative.SabarFineNumberWhitt
import Mathlib.Tactic.Linarith

/-!
# Ascending one-Naples preferences and Fine numbers

Padding the preference path gives a Dyck word. Starting with preference one and recovering
within two steps mean precisely that every excursion from zero has semilength at least two.
First-return decomposition counts these hill-free words; the Whitt identities identify the
resulting recurrence with that of the Fine numbers.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Number of ascending $k$-Naples parking functions starting with $1$.** For natural numbers
$n$ and $k$, $U_{n,k}$ is the number of weakly increasing $k$-Naples parking functions
$(a_1, \dots, a_n)$ of length $n$ with $a_1 = 1$; in particular $U_{0,k} = 0$.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 3. -/
public def ascendingNaplesOneCount (n k : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin n => Finset.Icc 1 n).filter fun α =>
    (∀ i j : Fin n, i ≤ j → α i ≤ α j) ∧ IsNaplesParkingFunction k α ∧
      ∃ i : Fin n, i.val = 0 ∧ α i = 1).card

end

namespace AscendingNaplesFine

open DyckStep

-- A return to the axis starts a nontrivial excursion, not a single hill.
private def HillFree (w : DyckWord) : Prop :=
  ∀ t, t + 2 ≤ w.toList.length → dyckStepHeight w.toList t = 0 →
    dyckStepHeight w.toList (t + 2) = 2

private lemma nonnegHeight (w : DyckWord) (i : ℕ) : 0 ≤ dyckStepHeight w.toList i := by
  have := w.count_D_le_count_U i
  rw [dyckStepHeight_eq]
  omega

private lemma stepHeight (l : List DyckStep) {i : ℕ} (hi : i < l.length) :
    dyckStepHeight l (i + 1) = dyckStepHeight l i + (if l[i]? = some U then 1 else -1) := by
  simp only [dyckStepHeight_eq, List.take_succ_eq_append_getElem hi, List.count_append,
    List.getElem?_eq_getElem hi]
  cases l[i] <;> simp <;> omega

private lemma height_le_next (l : List DyckStep) {i : ℕ} (hi : i < l.length) :
    dyckStepHeight l (i + 1) ≤ dyckStepHeight l i + 1 := by
  rw [stepHeight l hi]
  split <;> omega

private lemma firstUp (w : DyckWord) (h : 0 < w.toList.length) : w.toList[0]? = some U := by
  have hn := List.length_pos_iff.mp h
  rw [List.getElem?_eq_getElem h, ← List.head_eq_getElem hn, w.head_eq_U hn]

private lemma free_iff_test {n : ℕ} (w : DyckWord) (hw : w.semilength = n + 1) :
    HillFree w ↔ w.toList[1]? = some U ∧ DownTest n 1 w.toList := by
  have len := w.two_mul_semilength_eq_length
  rw [hw] at len
  have h0 := stepHeight w.toList (i := 0) (by omega)
  simp only [firstUp w (by omega), ite_true, dyckStepHeight_zero, zero_add] at h0
  have h1 := stepHeight w.toList (i := 1) (by omega)
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h2 := h 0 (by omega) (dyckStepHeight_zero _)
      change dyckStepHeight w.toList 2 = 2 at h2
      by_contra hne
      rw [ite_eq_right hne, h0, h2] at h1
      norm_num at h1
    · intro i hi _ hneg
      have hz := nonnegHeight w (i + 1)
      have he := h (i + 1) (by omega) (by omega)
      exact ⟨i + 1 + 2, by omega, by omega, by omega, by omega⟩
  · rintro ⟨hu, hr⟩ t ht hz
    cases t with
    | zero => simpa [hu, h0] using h1
    | succ i =>
      have ha := stepHeight w.toList (i := i) (by omega)
      have hd : w.toList[i]? = some D := by
        rw [List.getElem?_eq_getElem (by omega : i < w.toList.length)] at ha ⊢
        have := nonnegHeight w i
        cases e : w.toList[i] <;> simp_all; omega
      obtain ⟨j, hj, hj', _, hpos⟩ := hr i (by omega) hd (by omega)
      have h₁ := height_le_next w.toList (i := i + 1) (by omega)
      have h₂ := height_le_next w.toList (i := i + 2) (by omega)
      change dyckStepHeight w.toList (i + 2) ≤ dyckStepHeight w.toList (i + 1) + 1 at h₁
      change dyckStepHeight w.toList (i + 3) ≤ dyckStepHeight w.toList (i + 2) + 1 at h₂
      change dyckStepHeight w.toList (i + 1) = 0 at hz
      rw [hz] at h₁
      change dyckStepHeight w.toList (i + 3) = 2
      rcases (show j = i + 2 ∨ j = i + 3 by omega) with rfl | rfl <;> omega

private lemma ends_down_down (w : DyckWord) (len : 2 ≤ w.toList.length) (h : HillFree w) :
    List.replicate 2 D <:+ w.toList := by
  let l := w.toList
  let i := l.length - 2
  have he : i + 2 = l.length := by dsimp [i, l]; omega
  have hfin : dyckStepHeight l (i + 2) = 0 := by
    rw [he, dyckStepHeight_full_eq, show l.count U = l.count D from w.count_U_eq_count_D]
    omega
  have hs := stepHeight l (i := i) (by omega)
  have ht := stepHeight l (i := i + 1) (by omega)
  have hnon := nonnegHeight w i
  change 0 ≤ dyckStepHeight l i at hnon
  have hnot : dyckStepHeight l i ≠ 0 := fun hz => by
    have := h i he.le hz
    change dyckStepHeight l (i + 2) = 2 at this
    omega
  have hpair : l[i] = D ∧ l[i + 1] = D := by
    rw [List.getElem?_eq_getElem (by omega : i < l.length)] at hs
    rw [List.getElem?_eq_getElem (by omega : i + 1 < l.length)] at ht
    cases a : l[i] <;> cases b : l[i + 1] <;> simp_all; omega
  refine ⟨l.take i, ?_⟩
  change l.take i ++ [D, D] = l
  conv_rhs => rw [← List.take_append_drop i l]
  congr 1
  rw [List.drop_eq_getElem_cons (by omega : i < l.length),
    List.drop_eq_getElem_cons (by omega : i + 1 < l.length), he, List.drop_length,
    hpair.1, hpair.2]

private lemma nest_height (p : DyckWord) {j : ℕ} (hj : j ≤ p.toList.length) :
    dyckStepHeight p.nest.toList (j + 1) = dyckStepHeight p.toList j + 1 := by
  change dyckStepHeight (U :: (p.toList ++ [D])) (j + 1) = _
  simp [Nat.sub_eq_zero_of_le hj]

private lemma free_node (p q : DyckWord) : HillFree (p.nest + q) ↔ p ≠ 0 ∧ HillFree q := by
  let a := p.nest.toList.length
  have ha : a = p.toList.length + 2 := by change (U :: (p.toList ++ [D])).length = _; simp
  have len : (p.nest + q).toList.length = a + q.toList.length := List.length_append
  have before (t : ℕ) (ht : t ≤ a) :
      dyckStepHeight (p.nest + q).toList t = dyckStepHeight p.nest.toList t := by
    change dyckStepHeight (p.nest.toList ++ q.toList) t = _
    simp [Nat.sub_eq_zero_of_le ht, a] at *
  have after (t : ℕ) : dyckStepHeight (p.nest + q).toList (a + t) =
      dyckStepHeight q.toList t := by
    change dyckStepHeight (p.nest.toList ++ q.toList) (a + t) = _
    rw [dyckStepHeight_append, dyckStepHeight_eq,
      List.take_of_length_le (by change a ≤ a + t; omega), p.nest.count_U_eq_count_D]
    simp [a]
  have two : dyckStepHeight (p.nest + q).toList 2 = 2 ↔ p ≠ 0 := by
    rw [before 2 (by omega)]
    by_cases e : p = 0
    · subst p; decide
    · have hlen := List.length_pos_iff.mpr (DyckWord.toList_ne_nil.mpr e)
      have hh := stepHeight p.toList (i := 0) hlen
      rw [nest_height p (j := 1) hlen]
      simp [e, firstUp p hlen] at hh ⊢
      omega
  constructor
  · intro h
    refine ⟨two.mp (h 0 (by omega) (by simp)), fun t ht hz => ?_⟩
    have he := h (a + t) (by omega) ((after t).trans hz)
    rwa [Nat.add_assoc, after] at he
  · rintro ⟨hp, hq⟩ t ht hz
    by_cases hta : a ≤ t
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hta
      rw [after] at hz
      rw [Nat.add_assoc, after]
      exact hq s (by omega) hz
    · cases t with
      | zero => exact two.mpr hp
      | succ t =>
        rw [before _ (by omega), nest_height p (by omega)] at hz
        have := nonnegHeight p t
        omega

private abbrev Words (n : ℕ) := {w : DyckWord // w.semilength = n}

private noncomputable def hillCount (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun w : Words n => HillFree w.1).card

private abbrev Starts {n : ℕ} (α : Fin n → ℕ) := ∃ i : Fin n, i.val = 0 ∧ α i = 1

private lemma starts_iff_up {n : ℕ} (hn : 1 ≤ n) (a : Asc n 1) :
    Starts a.1 ↔ preferencePath a.1 ⟨0, by omega⟩ = true := by
  rw [preferencePath_true_iff a.2.2.1 a.2.1]
  apply exists_congr; intro i
  have := (a.2.2.1 i).1
  change i.val = 0 ∧ a.1 i = 1 ↔ i.val + (a.1 i - 1) = 0
  omega

private lemma second_pad {n : ℕ} (hn : 1 ≤ n) {p : Fin (2 * n) → Bool}
    (hp : IsKDyckPath n 1 p) :
    (toPaddedWord hp).1.toList[1]? = some U ↔ p ⟨0, by omega⟩ = true := by
  change (U :: (steps p ++ [D]))[1]? = some U ↔ _
  have ht : 0 < (steps p).length := by rw [length_steps]; omega
  rw [List.getElem?_cons_succ, List.getElem?_append_left ht, List.getElem?_eq_getElem ht]
  simp [steps, stepEquiv]

private lemma parking_eq_hill {n : ℕ} (hn : 1 ≤ n) : ascendingNaplesOneCount n 1 =
    hillCount (n + 1) := by
  classical
  let s := (Fintype.piFinset fun _ : Fin n => Finset.Icc 1 n).filter fun α =>
    (∀ i j : Fin n, i ≤ j → α i ≤ α j) ∧ IsNaplesParkingFunction 1 α ∧ Starts α
  have spec (α) : α ∈ s ↔ (Monotone α ∧ IsNaplesParkingFunction 1 α) ∧ Starts α := by
    simp only [s, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
    exact ⟨fun h => ⟨⟨fun _ _ hij => h.2.1 _ _ hij, h.2.2.1⟩, h.2.2.2⟩,
      fun ⟨⟨hm, hp⟩, h⟩ => ⟨hp.1, fun _ _ hij => hm hij, hp, h⟩⟩
  let a (x : s) : Asc n 1 := ⟨x.1, ((spec x.1).mp x.2).1⟩
  let f (x : s) : Words (n + 1) := toPaddedWord (valid_path (a x))
  have image_free (x : s) : HillFree (f x).1 := by
    apply (free_iff_test _ (f x).2).mpr
    exact ⟨(second_pad hn _).mpr ((starts_iff_up hn _).mp ((spec _).mp x.2).2),
      (recover_iff_pad (valid_path (a x))).mp (ascToWalk (a x)).2.2⟩
  change s.card = (Finset.univ.filter fun w : Words (n + 1) => HillFree w.1).card
  rw [← Fintype.card_coe, ← Fintype.card_subtype]
  apply Fintype.card_congr
  apply Equiv.ofBijective (fun x : s => (⟨f x, image_free x⟩ : {w : Words (n + 1) // HillFree w.1}))
  constructor
  · intro x y hxy
    have ef : f x = f y := congrArg Subtype.val hxy
    have ep := (paddedPathEquiv (k := 1) hn).injective (a₁ := ⟨_, valid_path (a x)⟩)
      (a₂ := ⟨_, valid_path (a y)⟩) (Subtype.ext ef)
    have ew : preferencePath (a x).1 = preferencePath (a y).1 := congrArg Subtype.val ep
    have ea := (ascEquivWalk (k := 1) hn).injective (a₁ := a x) (a₂ := a y)
      (Subtype.ext ew)
    have ex : (a x).1 = (a y).1 := congrArg Subtype.val ea
    exact Subtype.ext ex
  · rintro ⟨w, hw⟩
    have cert := (free_iff_test _ w.2).mp hw
    have len := w.1.two_mul_semilength_eq_length
    rw [w.2] at len
    have hnw : w.1.toList ≠ [] := List.length_pos_iff.mp (by omega)
    have pref : List.replicate 1 U <+: w.1.toList := by
      refine ⟨w.1.toList.tail, ?_⟩
      change U :: w.1.toList.tail = w.1.toList
      rw [← w.1.head_eq_U hnw, List.cons_head_tail]
    obtain ⟨p, ep⟩ := (paddedPathEquiv (k := 1) hn).surjective
      ⟨w, pref, ends_down_down w.1 (by omega) hw⟩
    have eqw := congrArg (fun z : {w : Words (n + 1) //
      List.replicate 1 U <+: w.1.toList ∧ List.replicate 2 D <:+ w.1.toList} => z.1) ep
    change toPaddedWord p.2 = w at eqw
    have hrec : Recovery p.1 1 := (recover_iff_pad p.2).mpr (by
      change DownTest n 1 (toPaddedWord p.2).1.toList; rw [eqw]; exact cert.2)
    obtain ⟨v, ev⟩ := (ascEquivWalk (k := 1) hn).surjective ⟨p.1, p.2, hrec⟩
    have eqp := congrArg (fun z : Walk n 1 => z.1) ev
    change preferencePath v.1 = p.1 at eqp
    have st : Starts v.1 := (starts_iff_up hn v).mpr (by
      rw [eqp, ← second_pad hn p.2, eqw]; exact cert.1)
    let x : s := ⟨v.1, (spec _).mpr ⟨v.2, st⟩⟩
    refine ⟨x, Subtype.ext ?_⟩
    have eqk : (⟨preferencePath v.1, valid_path v⟩ : {p // IsKDyckPath n 1 p}) = p :=
      Subtype.ext eqp
    exact (congrArg (fun z => ((paddedPathEquiv (k := 1) hn) z).1) eqk).trans eqw

open nondecreasingDyck_subword_UUU PowerSeries

private noncomputable def weight (w : DyckWord) : Polynomial ℤ := by
  classical
  exact if HillFree w then 1 else 0

private lemma hill_recurrence (n : ℕ) :
    2 * hillCount (n + 1) + hillCount n = catalan (n + 1) := by
  classical
  let allW := fun _ : DyckWord => (1 : Polynomial ℤ)
  let cat := enumerator allW
  let h := enumerator weight
  have hc : cat = 1 + X * (cat * cat) := by
    simpa [cat, allW, enum_zero] using
      enum_node allW allW allW 0 0 (by intro p q; simp [allW])
  have emp : enumerator (fun p => allW p - emptyWeight p) = cat - 1 := by
    rw [← enum_empty]; ext1 j
    simp [enumerator, cat, Finset.sum_sub_distrib]
  have hw0 : HillFree 0 := by intro t ht; change t + 2 ≤ 0 at ht; omega
  have hw : h = 1 + X * ((cat - 1) * h) := by
    have node := enum_node weight (fun p => allW p - emptyWeight p) weight 0 0 (by
      intro p q; by_cases hp : p = 0 <;> by_cases hq : HillFree q <;>
        simp [weight, free_node, hp, hq, allW, emptyWeight])
    simpa only [emp, enum_zero, zero_mul, add_zero, show weight 0 = 1 by simp [weight, hw0],
      map_one] using node
  have rel : (2 + X) * h = cat + 1 := by
    calc
      _ = ((cat + 1) * (1 - X * (cat - 1))) * h := by
        congr 1
        linear_combination -hc
      _ = cat + 1 := by linear_combination (cat + 1) * hw
  have ccat (j : ℕ) : coeff j cat = (catalan j : Polynomial ℤ) := by
    rw [show cat = enumerator allW from rfl, enum_paths]
    simp [allW, DyckWord.card_dyckWord_semilength_eq_catalan]
  have ch (j : ℕ) : coeff j h = (hillCount j : Polynomial ℤ) := by
    rw [show h = enumerator weight from rfl, enum_paths]
    simp [weight, hillCount, Finset.sum_boole]
  rw [add_mul, two_mul] at rel
  have e := congrArg (coeff (R := Polynomial ℤ) (n + 1)) rel
  simp only [map_add, coeff_succ_X_mul, ch, ccat, coeff_one, Nat.succ_ne_zero, ite_false,
    add_zero] at e
  exact_mod_cast (show (2 : Polynomial ℤ) * hillCount (n + 1) + hillCount n = catalan (n + 1)
    by simpa only [two_mul] using e)

private lemma fine_succ (n : ℕ) (hn : 1 ≤ n) :
    2 * fineNumber (n + 1) + fineNumber n = catalan (n + 1) := by
  have h₁ := two_pow_mul_fineNumber_eq_whittGeneralizedCatalan n hn
  have h₂ := two_pow_mul_fineNumber_eq_whittGeneralizedCatalan (n + 1) (by omega)
  have h₃ := whittGeneralizedCatalan_two_add_succ (n + 1) (by omega)
  have h : (2 : ℚ) ^ (n + 2) * (2 * fineNumber (n + 1) + fineNumber n - catalan (n + 1)) = 0 := by
    rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ (2 : ℚ), pow_succ (-1 : ℚ)] at h₂
    linear_combination h₁ + h₂ + h₃
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity))

private lemma count_eq_fine (n : ℕ) : (hillCount (n + 1) : ℚ) = fineNumber (n + 1) := by
  induction n with
  | zero =>
    have z : hillCount 0 = 1 := by
      classical
      have hz (w : Words 0) : w.1.toList.length = 0 := by
        rw [← w.1.two_mul_semilength_eq_length, w.2]
      have allFree (w : Words 0) : HillFree w.1 := fun t ht _ => by have := hz w; omega
      simp [hillCount, allFree, DyckWord.card_dyckWord_semilength_eq_catalan]
    have h := hill_recurrence 0
    change 2 * hillCount 1 + hillCount 0 = catalan 1 at h
    rw [z, catalan_one] at h
    have e : hillCount 1 = 0 := by omega
    rw [show 0 + 1 = 1 by rfl, e]
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  | succ n ih =>
    have h : 2 * (hillCount (n + 1 + 1) : ℚ) + hillCount (n + 1) = catalan (n + 1 + 1) := by
      exact_mod_cast hill_recurrence (n + 1)
    rw [ih] at h
    linarith [fine_succ (n + 1) (by omega)]

end AscendingNaplesFine

open AscendingNaplesFine in
/-- **Ascending $1$-Naples parking functions starting with $1$ and Fine numbers.** For every
natural number $n$, the number $U_{n,1}$ of weakly increasing $1$-Naples parking functions of
length $n$ whose first entry is $1$ equals the Fine number $F(n + 1)$, where the Fine numbers
$1, 0, 1, 2, 6, 18, \dots$ are indexed so that $F(0) = 1$ and $F(1) = 0$ (OEIS A000957).

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 4. -/
public theorem ascendingNaplesOneCount_one_eq_fineNumber (n : ℕ) :
    (ascendingNaplesOneCount n 1 : ℚ) = fineNumber (n + 1) := by
  cases n with
  | zero =>
    rw [show ascendingNaplesOneCount 0 1 = 0 by decide]
    norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
  | succ n => rw [parking_eq_hill (by omega : 1 ≤ n + 1), count_eq_fine]

end MetaMathlibExt

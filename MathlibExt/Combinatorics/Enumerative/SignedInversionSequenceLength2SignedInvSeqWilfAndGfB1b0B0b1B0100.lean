/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2

/-!
# Signed inversion sequences avoiding four length-2 signed patterns

Both avoidance classes in Theorem 3 (C23) are encoded by one distinguished word or a pair
of positions, giving `n ^ 2 + 1` words of length `n`. Equality of these counts proves
Wilf-equivalence, and coefficient comparison proves the generating-function identity.

Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C23).
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

private abbrev Entry := ℕ × Bool
private abbrev Code (n : ℕ) := Unit ⊕ (Fin n × Fin n)
private def patterns (s : Bool) : Finset SignedPattern2 :=
  if s then {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
    ⟨.lt, false, false⟩}
  else {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
    ⟨.eq, false, false⟩}
private def rule (s : Bool) (x y : Entry) : Prop :=
  if s then
    (x.2 = true ∧ y.2 = true → x.1 ≠ y.1) ∧
    (x.2 = true ∧ y.2 = false → x.1 ≤ y.1) ∧
    (x.2 = false → y.1 ≤ x.1)
  else
    (x.2 = true ∧ y.2 = true → x.1 = y.1) ∧
    (x.2 = true ∧ y.2 = false → y.1 ≤ x.1) ∧
    (x.2 = false ∧ y.2 = false → x.1 ≠ y.1)
private def valid (s : Bool) {n : ℕ} (e : Fin n → Entry) : Prop :=
  (∀ i, (e i).1 ≤ i.val) ∧ ∀ i j, i < j → rule s (e i) (e j)
private theorem valid_iff (s : Bool) {n : ℕ} (e : Fin n → Entry) :
    valid s e ↔ (∀ i, (e i).1 ≤ i.val) ∧
      ∀ p ∈ patterns s, ¬ SignedInvSeqContains e p := by
  have pair (x y : Entry) : rule s x y ↔
      ∀ p ∈ patterns s, ¬ (compare x.1 y.1 = p.ord ∧
        x.2 = p.bar₁ ∧ y.2 = p.bar₂) := by
    cases s <;> cases hx : x.2 <;> cases hy : y.2 <;>
      simp [rule, patterns, hx, hy, Nat.compare_eq_lt, Nat.compare_eq_gt]; omega
  constructor
  · rintro ⟨hb, hr⟩
    refine ⟨hb, ?_⟩
    rintro p hp ⟨i, j, hij, h⟩
    exact (pair _ _).mp (hr i j hij) p hp h
  · rintro ⟨hb, ha⟩
    refine ⟨hb, fun i j hij => (pair _ _).mpr ?_⟩
    exact fun p hp h => ha p hp ⟨i, j, hij, h⟩
private def word (s : Bool) {n : ℕ} : Code n → Fin n → Entry
  | .inl _ => fun i => (i.val, s)
  | .inr (a, b) => fun i =>
      if s then
        if a.val ≤ b.val then
          if i.val < a.val then (i.val, true)
          else if a.val < b.val ∧ i.val = b.val then (a.val, true) else (a.val, false)
        else
          if i.val ≤ b.val then (i.val, true)
          else if i.val < a.val then (b.val + 1, false) else (b.val, false)
      else
        if i.val < a.val then (i.val, false)
        else if a.val < b.val ∧ i.val = b.val then (a.val, false) else (min a.val b.val, true)
private theorem word_valid (s : Bool) {n : ℕ} (c : Code n) : valid s (word s c) := by
  cases c with
  | inl u =>
      constructor
      · intro i; simp [word]
      · intro i j hij
        have hv : i.val < j.val := hij
        cases s <;> simp [word, rule] <;> omega
  | inr p =>
      obtain ⟨a, b⟩ := p
      constructor
      · intro i
        cases s <;> simp only [word, Bool.false_eq_true, ↓reduceIte]
        · split_ifs <;> simp <;> omega
        · split_ifs <;> simp <;> omega
      · intro i j hij
        have hij' : i.val < j.val := hij
        cases s <;> simp only [word, Bool.false_eq_true, ↓reduceIte]
        · split_ifs <;> simp_all [rule] <;> omega
        · split_ifs <;> simp_all [rule] <;> omega
private theorem b_at {n : ℕ} (a b : Fin n) :
    word false (.inr (a, b)) a = (min a.val b.val, true) := by
  simp only [word, Bool.false_eq_true, ↓reduceIte]
  split_ifs <;> simp_all; omega
private theorem extend_b {n : ℕ} (c : Code n) (v : ℕ) (t : Bool) (hb : v ≤ n)
    (hr : ∀ i, rule false (word false c i) (v, t)) :
    ∃ d : Code (n + 1), word false d = Fin.snoc (word false c) (v, t) := by
  cases c with
  | inl u =>
      cases t with
      | false =>
          have hv : v = n := by
            by_contra h
            have hvn : v < n := by omega
            have hneq := hr ⟨v, hvn⟩
            simp [rule, word] at hneq
          subst v
          refine ⟨.inl (), funext fun i => ?_⟩
          cases i using Fin.lastCases <;>
            simp only [word, Fin.val_last,
              Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
      | true =>
          refine ⟨.inr (Fin.last n, ⟨v, by omega⟩), funext fun i => ?_⟩
          cases i using Fin.lastCases <;>
            simp only [word, Bool.false_eq_true, ↓reduceIte, Fin.val_last,
              Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc] <;>
            split_ifs <;> simp_all <;> omega
  | inr p =>
      obtain ⟨a, b⟩ := p
      have ha := hr a
      have hwa := b_at a b
      rw [hwa] at ha
      cases t with
      | true =>
          have hv : v = min a.val b.val := by
            have hmv : min a.val b.val = v := by simpa [rule] using ha
            exact hmv.symm
          subst v
          refine ⟨.inr (a.castSucc, b.castSucc), funext fun i => ?_⟩
          cases i using Fin.lastCases <;>
            simp only [word, Bool.false_eq_true, ↓reduceIte, Fin.val_last,
              Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc];
            split_ifs <;> simp_all <;> omega
      | false =>
          have hv : v ≤ min a.val b.val := by
            simpa [rule] using ha
          have hba : a.val ≤ b.val := by
            by_contra h
            have hlt : b.val < a.val := by omega
            have hneq := hr ⟨v, by omega⟩
            simp [rule, word, show v < a.val by omega] at hneq
          have hva : a.val = v := by
            by_contra h
            have hlt : v < a.val := by omega
            have hneq := hr ⟨v, by omega⟩
            simp [rule, word, hlt] at hneq
          have hab : a.val = b.val := by
            by_contra h
            have hlt : a.val < b.val := by omega
            have hneq := hr b
            simp only [rule, word, Bool.false_eq_true, ↓reduceIte] at hneq
            split_ifs at hneq <;> simp_all; omega
          have hab' : a = b := Fin.ext hab
          subst b
          subst v
          refine ⟨.inr (a.castSucc, Fin.last n), funext fun i => ?_⟩
          cases i using Fin.lastCases <;>
            simp only [word, Bool.false_eq_true, ↓reduceIte, Fin.val_last,
              Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc] <;>
            split_ifs <;> simp_all <;> omega
private theorem extend_c {n : ℕ} (c : Code n) (v : ℕ) (t : Bool) (hb : v ≤ n)
    (hr : ∀ i, rule true (word true c i) (v, t)) :
    ∃ d : Code (n + 1), word true d = Fin.snoc (word true c) (v, t) := by
  cases c with
  | inl u =>
      cases t with
      | true =>
          have hv : v = n := by
            by_contra h
            have hvn : v < n := by omega
            have hneq := hr ⟨v, hvn⟩
            simp [rule, word] at hneq
          subst v
          refine ⟨.inl (), funext fun i => ?_⟩
          cases i using Fin.lastCases <;>
            simp only [word, Fin.val_last,
              Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc]
      | false =>
          have hvn : n ≤ v + 1 := by
            by_contra h
            have hl := hr ⟨v + 1, by omega⟩
            simp [rule, word] at hl
          by_cases hv : v = n
          · subst v
            refine ⟨.inr (Fin.last n, Fin.last n), funext fun i => ?_⟩
            cases i using Fin.lastCases <;>
              simp only [word, ↓reduceIte, Fin.val_last,
                Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc] <;>
              split_ifs <;> simp_all
          · have hn : n = v + 1 := by omega
            refine ⟨.inr (Fin.last n, ⟨v, by omega⟩), funext fun i => ?_⟩
            cases i using Fin.lastCases <;>
              simp only [word, ↓reduceIte, Fin.val_last,
                Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc] <;>
              split_ifs <;> simp_all <;> omega
  | inr p =>
      obtain ⟨a, b⟩ := p
      by_cases hab : a.val ≤ b.val
      · have ha := hr a
        have hwa : word true (.inr (a, b)) a = (a.val, false) := by
          simp [word, hab]
          omega
        rw [hwa] at ha
        have hv : v ≤ a.val := by simpa [rule] using ha
        cases t with
        | true =>
            have hva : v = a.val := by
              by_contra h
              have hlt : v < a.val := by omega
              have hneq := hr ⟨v, by omega⟩
              simp [rule, word, hab, hlt] at hneq
            have hba : a.val = b.val := by
              by_contra h
              have hlt : a.val < b.val := by omega
              have hneq := hr b
              simp only [rule, word, ↓reduceIte] at hneq
              split_ifs at hneq <;> simp_all; omega
            have hab' : a = b := Fin.ext hba
            subst b
            subst v
            refine ⟨.inr (a.castSucc, Fin.last n), funext fun i => ?_⟩
            cases i using Fin.lastCases <;>
              simp only [word, ↓reduceIte, Fin.val_last,
                Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc] <;>
              split_ifs <;> simp_all <;> omega
        | false =>
            by_cases hva : v = a.val
            · subst v
              refine ⟨.inr (a.castSucc, b.castSucc), funext fun i => ?_⟩
              cases i using Fin.lastCases <;>
                simp only [word, ↓reduceIte, Fin.val_last,
                  Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc];
                split_ifs <;> simp_all <;> omega
            · have hvnext : a.val = v + 1 := by
                by_contra h
                have hlt : v + 1 < a.val := by omega
                have hl := hr ⟨v + 1, by omega⟩
                simp [rule, word, hab, hlt] at hl
              have hba : a.val = b.val := by
                by_contra h
                have hlt : a.val < b.val := by omega
                have hl := hr b
                simp only [rule, word, Bool.false_eq_true, ↓reduceIte] at hl
                split_ifs at hl <;> simp_all; omega
              have hab' : a = b := Fin.ext hba
              subst b
              refine ⟨.inr (Fin.last n, ⟨v, by omega⟩), funext fun i => ?_⟩
              cases i using Fin.lastCases <;>
                simp only [word, ↓reduceIte, Fin.val_last,
                  Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc] <;>
                split_ifs <;> simp_all <;> omega
      · have hlt : b.val < a.val := by omega
        have ha := hr a
        have hb' := hr b
        have hwa : word true (.inr (a, b)) a = (b.val, false) := by
          simp [word, hab]
        have hwb : word true (.inr (a, b)) b = (b.val, true) := by
          simp [word, hab]
        rw [hwa] at ha
        rw [hwb] at hb'
        cases t with
        | false =>
            have hvle : v ≤ b.val := by simpa [rule] using ha
            have hvge : b.val ≤ v := by simpa [rule] using hb'
            have hv : v = b.val := Nat.le_antisymm hvle hvge
            subst v
            refine ⟨.inr (a.castSucc, b.castSucc), funext fun i => ?_⟩
            cases i using Fin.lastCases <;>
              simp only [word, ↓reduceIte, Fin.val_last,
                Fin.val_castSucc, Fin.snoc_last, Fin.snoc_castSucc];
              split_ifs <;> simp_all <;> omega
        | true =>
            have hv : v ≤ b.val := by simpa [rule] using ha
            have hneq := hr ⟨v, by omega⟩
            simp [rule, word, hab, show v ≤ b.val by omega] at hneq
private theorem representation (s : Bool) (n : ℕ) (e : Fin n → Entry) (he : valid s e) :
    ∃ c : Code n, word s c = e := by
  induction n with
  | zero => exact ⟨.inl (), funext fun i => i.elim0⟩
  | succ n ih =>
      have hp : valid s (Fin.init e) :=
        ⟨fun i => he.1 i.castSucc, fun i j hij =>
          he.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
      obtain ⟨c, hc⟩ := ih (Fin.init e) hp
      let x := e (Fin.last n)
      have hb : x.1 ≤ n := he.1 (Fin.last n)
      have hr : ∀ i, rule s (word s c i) x := by
        intro i
        rw [hc]
        exact he.2 i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
      have hd : ∃ d : Code (n + 1), word s d = Fin.snoc (word s c) x := by
        cases s
        · exact extend_b c x.1 x.2 hb hr
        · exact extend_c c x.1 x.2 hb hr
      obtain ⟨d, hd⟩ := hd
      exact ⟨d, hd.trans (by rw [hc]; exact Fin.snoc_init_self e)⟩
private theorem injective_b (n : ℕ) : Function.Injective (word false : Code n → _) := by
  intro c d h
  cases c with
  | inl u =>
      cases d with
      | inl v => rfl
      | inr p =>
          obtain ⟨a, b⟩ := p
          have ht := congrArg Prod.snd (congrFun h a)
          rw [b_at] at ht
          simp [word] at ht
  | inr p =>
      obtain ⟨a, b⟩ := p
      cases d with
      | inl u =>
          have ht := congrArg Prod.snd (congrFun h a)
          rw [b_at] at ht
          simp [word] at ht
      | inr q =>
          obtain ⟨a', b'⟩ := q
          have haa : a = a' := by
            apply Fin.ext
            by_contra hn
            rcases lt_or_gt_of_ne hn with hl | hl
            · have ht := congrArg Prod.snd (congrFun h a)
              rw [b_at] at ht
              simp [word, hl] at ht
            · have ht := congrArg Prod.snd (congrFun h a')
              rw [b_at] at ht
              simp [word, hl] at ht
          subst a'
          have hm := congrArg Prod.fst (congrFun h a)
          simp only [b_at] at hm
          have hbb : b = b' := by
            apply Fin.ext
            by_cases hb : b.val < a.val
            · omega
            · by_cases hb' : b'.val < a.val
              · omega
              · by_contra hn
                rcases lt_or_gt_of_ne hn with hl | hl
                · have ht := congrArg Prod.snd (congrFun h b')
                  simp only [word, Bool.false_eq_true, ↓reduceIte] at ht
                  split_ifs at ht <;> simp_all; omega
                · have ht := congrArg Prod.snd (congrFun h b)
                  simp only [word, Bool.false_eq_true, ↓reduceIte] at ht
                  split_ifs at ht <;> simp_all; omega
          subst b'
          rfl
private def pivot {n : ℕ} (a b : Fin n) : Fin n :=
  ⟨if a.val ≤ b.val then a.val else b.val + 1, by split_ifs <;> omega⟩
private theorem c_at {n : ℕ} (a b : Fin n) :
    (word true (.inr (a, b)) (pivot a b)).2 = false := by
  simp only [word, pivot, ↓reduceIte]
  split_ifs <;> simp_all; omega
private theorem c_before {n : ℕ} (a b i : Fin n) (hi : i.val < (pivot a b).val) :
    (word true (.inr (a, b)) i).2 = true := by
  simp only [word, pivot, ↓reduceIte] at hi ⊢
  split_ifs at hi ⊢ <;> simp_all
private theorem c_final {n : ℕ} (a b i : Fin n)
    (ha : a.val ≤ i.val) (hb : b.val ≤ i.val) :
    (word true (.inr (a, b)) i).1 = min a.val b.val := by
  simp only [word, ↓reduceIte]
  split_ifs <;> simp_all <;> omega
private theorem injective_c (n : ℕ) : Function.Injective (word true : Code n → _) := by
  intro c d h
  cases c with
  | inl u =>
      cases d with
      | inl v => rfl
      | inr p =>
          obtain ⟨a, b⟩ := p
          have ht := congrArg Prod.snd (congrFun h (pivot a b))
          rw [c_at] at ht
          simp [word] at ht
  | inr p =>
      obtain ⟨a, b⟩ := p
      cases d with
      | inl u =>
          have ht := congrArg Prod.snd (congrFun h (pivot a b))
          rw [c_at] at ht
          simp [word] at ht
      | inr q =>
          obtain ⟨a', b'⟩ := q
          have hp : (pivot a b).val = (pivot a' b').val := by
            by_contra hn
            rcases lt_or_gt_of_ne hn with hl | hl
            · have ht := congrArg Prod.snd (congrFun h (pivot a b))
              rw [c_at, c_before a' b' _ hl] at ht
              contradiction
            · have ht := congrArg Prod.snd (congrFun h (pivot a' b'))
              rw [c_at, c_before a b _ hl] at ht
              contradiction
          let i : Fin n := ⟨n - 1, by omega⟩
          have hm := congrArg Prod.fst (congrFun h i)
          rw [c_final a b i (by dsimp [i]; omega) (by dsimp [i]; omega),
            c_final a' b' i (by dsimp [i]; omega) (by dsimp [i]; omega)] at hm
          have hab : (a.val ≤ b.val) ↔ (a'.val ≤ b'.val) := by
            simp only [pivot] at hp
            split_ifs at hp <;> omega
          by_cases hl : a.val ≤ b.val
          · have hl' : a'.val ≤ b'.val := hab.mp hl
            have haa : a = a' := by
              apply Fin.ext
              simp only [pivot, ite_eq_left hl, ite_eq_left hl'] at hp
              exact hp
            subst a'
            have hbb : b = b' := by
              apply Fin.ext
              by_contra hn
              rcases lt_or_gt_of_ne hn with hh | hh
              · have ht := congrArg Prod.snd (congrFun h b')
                simp only [word, ↓reduceIte] at ht
                split_ifs at ht <;> simp_all <;> omega
              · have ht := congrArg Prod.snd (congrFun h b)
                simp only [word, ↓reduceIte] at ht
                split_ifs at ht <;> simp_all <;> omega
            subst b'
            rfl
          · have hl' : ¬ a'.val ≤ b'.val := fun hh => hl (hab.mpr hh)
            have hbb : b = b' := by
              apply Fin.ext
              simp only [pivot, ite_eq_right hl, ite_eq_right hl'] at hp
              omega
            subst b'
            have haa : a = a' := by
              apply Fin.ext
              by_contra hn
              rcases lt_or_gt_of_ne hn with hh | hh
              · have ht := congrArg Prod.fst (congrFun h a)
                simp only [word, ↓reduceIte] at ht
                split_ifs at ht <;> simp_all
              · have ht := congrArg Prod.fst (congrFun h a')
                simp only [word, ↓reduceIte] at ht
                split_ifs at ht <;> simp_all
            subst a'
            rfl
private theorem count_formula (s : Bool) (n : ℕ) :
    signedInvAvoidCount (patterns s) n = n ^ 2 + 1 := by
  let f : Code n → {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val) ∧
      ∀ p ∈ patterns s, ¬ SignedInvSeqContains e p} :=
    fun c => ⟨word s c, (valid_iff s _).mp (word_valid s c)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro c d h
      have hw : word s c = word s d := congrArg Subtype.val h
      cases s
      · exact injective_b n hw
      · exact injective_c n hw
    · intro e
      obtain ⟨c, hc⟩ := representation s n e.val ((valid_iff s _).mpr e.property)
      exact ⟨c, Subtype.ext hc⟩
  rw [signedInvAvoidCount_eq_card, ← Nat.card_congr (Equiv.ofBijective f hf)]
  simp [Code, pow_two, Nat.add_comm]
private theorem generating_function :
    (1 - X) ^ 3 * signedInvAvoidGF (patterns false) = 1 - X + 2 * X ^ 2 := by
  let F := signedInvAvoidGF (patterns false)
  change (1 - X) ^ 3 * F = 1 - X + 2 * X ^ 2
  have expand : (1 - X) ^ 3 * F =
      F - (X * F + X * F + X * F) +
        (X * (X * F) + X * (X * F) + X * (X * F)) - X * (X * (X * F)) := by
    ring
  rw [expand]
  ext n
  rcases n with _ | _ | _ | n
  · norm_num [F, signedInvAvoidGF, coeff_X, coeff_zero_X_mul, coeff_signedInvAvoidGF, count_formula]
  · norm_num [F, coeff_X, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_signedInvAvoidGF, count_formula]
  · norm_num [F, coeff_X, coeff_succ_X_mul, coeff_zero_X_mul,
      coeff_signedInvAvoidGF, count_formula]
  · simp only [map_add, map_sub, coeff_succ_X_mul, F,
      coeff_signedInvAvoidGF, count_formula]
    norm_num [coeff_X]
    ring

/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar1, \bar01, 00\}$.** For a set $B$
of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B = \{\bar1\bar0, \bar0\bar1, \bar01, 00\}$ and $C = \{\bar10, \bar0\bar0, 0\bar1, 01\}$. Then
$|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and $(1 - x)^3 F_B(x) = 1 - x + 2x^2$, that is,
$F_B(x) = (1 - x + 2x^2)/(1 - x)^3$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C23) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_00 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.lt, false, false⟩} ∧
    ((1 - X) ^ 3) * signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.eq, false, false⟩} =
      1 - X + 2 * X ^ 2
    := by
  constructor
  · funext n
    change signedInvAvoidCount (patterns false) n = signedInvAvoidCount (patterns true) n
    rw [count_formula, count_formula]
  · exact generating_function

end

end MetaMathlibExt

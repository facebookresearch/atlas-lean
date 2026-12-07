/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2

/-!
# A marking bijection for two sets of signed inversion patterns

The first bar fixes the maximum barred magnitude, and each later bar gives the current
minimum. The bijection exchanges the ordinary maximum and the barred minimum; these
two choices leave both extrema unchanged. All other choices are permitted by both rules
or neither rule. The same transformation in both directions proves the Wilf-equivalence.
-/

namespace MetaMathlibExt

private abbrev SignedEntry := ℕ × Bool
private abbrev SignedExtrema := Option (ℕ × ℕ)

-- For barred letters, `strict = true` forbids equality; for ordinary letters it permits it.
private def barRule (strict : Bool) (a b : ℕ) : Prop :=
  if strict then b < a else b ≤ a

private def plainRule (strict : Bool) (a b : ℕ) : Prop :=
  if strict then a ≤ b else a < b

private def pairRule (strict : Bool) (x y : SignedEntry) : Prop :=
  x.2 = true → if y.2 then barRule strict x.1 y.1 else plainRule strict x.1 y.1

private def validPairs (strict : Bool) {n : ℕ} (e : Fin n → SignedEntry) : Prop :=
  ∀ i j, i < j → pairRule strict (e i) (e j)

private def bounded {n : ℕ} (e : Fin n → SignedEntry) : Prop :=
  ∀ i, (e i).1 ≤ i.val

-- The state is empty before the first bar; afterwards it stores the maximum and minimum.
private def records {n : ℕ} (e : Fin n → SignedEntry) : SignedExtrema → Prop
  | none => ∀ i, (e i).2 = false
  | some (hi, lo) => (∃ i, e i = (hi, true)) ∧ (∃ i, e i = (lo, true)) ∧
      ∀ i, (e i).2 = true → lo ≤ (e i).1 ∧ (e i).1 ≤ hi

private def permitted (strict : Bool) (s : SignedExtrema) (x : SignedEntry) : Prop :=
  match s with
  | none => True
  | some (hi, lo) => if x.2 then barRule strict lo x.1 else plainRule strict hi x.1

private def updateExtrema (s : SignedExtrema) (x : SignedEntry) : SignedExtrema :=
  if x.2 then some (s.elim x.1 Prod.fst, x.1) else s

private def appendEntry {n : ℕ} (e : Fin n → SignedEntry) (x : SignedEntry) :
    Fin (n + 1) → SignedEntry :=
  Fin.snoc (α := fun _ => SignedEntry) e x

@[simp] private theorem appendEntry_castSucc {n : ℕ} (e : Fin n → SignedEntry)
    (x : SignedEntry) (i : Fin n) : appendEntry e x i.castSucc = e i := by
  simp [appendEntry]

@[simp] private theorem appendEntry_last {n : ℕ} (e : Fin n → SignedEntry) (x : SignedEntry) :
    appendEntry e x (Fin.last n) = x := by
  simp [appendEntry]

private theorem appendEntry_init {n : ℕ} (e : Fin (n + 1) → SignedEntry) :
    appendEntry (Fin.init e) (e (Fin.last n)) = e :=
  Fin.snoc_init_self e

private theorem permitted_iff {n : ℕ} {e : Fin n → SignedEntry} {s : SignedExtrema}
    (h : records e s) (strict : Bool) (x : SignedEntry) :
    permitted strict s x ↔ ∀ i, pairRule strict (e i) x := by
  cases s with
  | none => simp only [records] at h; simp [permitted, pairRule, h]
  | some p =>
      obtain ⟨hi, lo⟩ := p
      obtain ⟨⟨i, hi_eq⟩, ⟨j, lo_eq⟩, hull⟩ := h
      constructor
      · intro hx k hk
        obtain ⟨hl, hh⟩ := hull k hk
        cases strict <;> cases ht : x.2 <;>
          simp [permitted, ht, barRule, plainRule] at hx ⊢ <;> omega
      · intro hx
        cases ht : x.2
        · simpa [permitted, pairRule, hi_eq, ht] using hx i
        · simpa [permitted, pairRule, lo_eq, ht] using hx j

private theorem records_append {n : ℕ} {e : Fin n → SignedEntry} {s : SignedExtrema}
    {strict : Bool} {x : SignedEntry} (h : records e s) (hx : permitted strict s x) :
    records (appendEntry e x) (updateExtrema s x) := by
  cases s with
  | none =>
      cases ht : x.2
      · simp only [updateExtrema, ht, Bool.false_eq_true, ↓reduceIte, records] at h ⊢
        intro i
        cases i using Fin.lastCases with
        | last => simp [ht]
        | cast j => simpa using h j
      · simp only [updateExtrema, ht, ↓reduceIte, Option.elim, records]
        refine ⟨⟨Fin.last n, by simp [Prod.ext_iff, ht]⟩,
          ⟨Fin.last n, by simp [Prod.ext_iff, ht]⟩, ?_⟩
        intro i
        cases i using Fin.lastCases with
        | last => simp
        | cast j => simp [h j]
  | some p =>
      obtain ⟨hi, lo⟩ := p
      obtain ⟨⟨i, hi_eq⟩, ⟨j, lo_eq⟩, hull⟩ := h
      cases ht : x.2
      · simp only [updateExtrema, ht, Bool.false_eq_true, ↓reduceIte, records]
        refine ⟨⟨i.castSucc, by simpa using hi_eq⟩, ⟨j.castSucc, by simpa using lo_eq⟩, ?_⟩
        intro k
        cases k using Fin.lastCases with
        | last => simp [ht]
        | cast a => simpa using hull a
      · have hlo : x.1 ≤ lo := by
          cases strict <;> simp [permitted, ht, barRule] at hx <;> omega
        have htop : lo ≤ hi := by
          simpa only [lo_eq] using (hull j (by simp [lo_eq])).2
        simp only [updateExtrema, ht, ↓reduceIte, Option.elim, records]
        refine ⟨⟨i.castSucc, by simpa using hi_eq⟩,
          ⟨Fin.last n, by simp [Prod.ext_iff, ht]⟩, ?_⟩
        intro k
        cases k using Fin.lastCases with
        | last => simpa [ht] using hlo.trans htop
        | cast a =>
            simpa only [appendEntry_castSucc] using
              fun ha => And.intro (hlo.trans (hull a ha).1) (hull a ha).2

private theorem validPairs_append {n : ℕ} (strict : Bool) (e : Fin n → SignedEntry)
    (x : SignedEntry) :
    validPairs strict (appendEntry e x) ↔
      validPairs strict e ∧ ∀ i, pairRule strict (e i) x := by
  constructor
  · intro h
    constructor
    · intro i j hij
      simpa using h i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    · intro i
      simpa using h i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
  · rintro ⟨h, hx⟩ i j
    refine Fin.lastCases ?_ (fun j' => ?_) j
    · refine Fin.lastCases (by simp) (fun i' _ => ?_) i
      simpa using hx i'
    · refine Fin.lastCases (by simp [not_lt_of_ge (Fin.le_last j'.castSucc)]) (fun i' hij => ?_) i
      simpa using h i' j' (Fin.castSucc_lt_castSucc_iff.mp hij)

private theorem bounded_append {n : ℕ} (e : Fin n → SignedEntry) (x : SignedEntry) :
    bounded (appendEntry e x) ↔ bounded e ∧ x.1 ≤ n := by
  constructor
  · exact fun h => ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩
  · rintro ⟨h, hx⟩ i
    exact Fin.lastCases (by simpa using hx) (fun j => by simpa using h j) i

private def extrema : (n : ℕ) → (Fin n → SignedEntry) → SignedExtrema
  | 0, _ => none
  | n + 1, e => updateExtrema (extrema n (Fin.init e)) (e (Fin.last n))

@[simp] private theorem extrema_append {n : ℕ} (e : Fin n → SignedEntry) (x : SignedEntry) :
    extrema (n + 1) (appendEntry e x) = updateExtrema (extrema n e) x := by
  simp [extrema, appendEntry]

private theorem extrema_records (strict : Bool) {n : ℕ} (e : Fin n → SignedEntry)
    (h : validPairs strict e) : records e (extrema n e) := by
  induction n with
  | zero => exact fun i => i.elim0
  | succ n ih =>
      let p := Fin.init e
      let x := e (Fin.last n)
      have he : appendEntry p x = e := appendEntry_init e
      rw [← he] at h ⊢
      obtain ⟨hp, hx⟩ := (validPairs_append strict p x).mp h
      have hr := ih p hp
      rw [extrema_append]
      exact records_append hr ((permitted_iff hr strict x).mpr hx)

-- Exchange the two boundary choices. Either boundary choice leaves the state unchanged.
private def remark : SignedExtrema → SignedEntry → SignedEntry
  | none => id
  | some (hi, lo) => Equiv.swap (hi, false) (lo, true)

@[simp] private theorem remark_twice (s : SignedExtrema) (x : SignedEntry) :
    remark s (remark s x) = x := by
  cases s with
  | none => rfl
  | some p => obtain ⟨hi, lo⟩ := p; exact Equiv.swap_apply_self _ _ _

private theorem remark_step {n : ℕ} {e : Fin n → SignedEntry} {s : SignedExtrema}
    {strict : Bool} {x : SignedEntry} (hr : records e s) (hb : bounded e) (hx : x.1 ≤ n)
    (hp : permitted strict s x) :
    (remark s x).1 ≤ n ∧ permitted (!strict) s (remark s x) ∧
      updateExtrema s (remark s x) = updateExtrema s x := by
  cases s with
  | none => exact ⟨hx, trivial, rfl⟩
  | some p =>
      obtain ⟨hi, lo⟩ := p
      obtain ⟨⟨i, hi_eq⟩, ⟨j, lo_eq⟩, -⟩ := hr
      have hi_bound : hi ≤ n := by
        have h := hb i
        rw [hi_eq] at h
        exact h.trans (Nat.le_of_lt i.isLt)
      have lo_bound : lo ≤ n := by
        have h := hb j
        rw [lo_eq] at h
        exact h.trans (Nat.le_of_lt j.isLt)
      by_cases hplain : x = (hi, false)
      · subst x
        cases strict <;>
          simp [remark, Equiv.swap_apply_left, permitted, barRule, plainRule, updateExtrema,
            lo_bound] at hp ⊢
      · by_cases hbar : x = (lo, true)
        · subst x
          cases strict <;>
            simp [remark, Equiv.swap_apply_right, permitted, barRule, plainRule,
              updateExtrema, hi_bound] at hp ⊢
        · have hsame : remark (some (hi, lo)) x = x := Equiv.swap_apply_of_ne_of_ne hplain hbar
          rw [hsame]
          refine ⟨hx, ?_, rfl⟩
          obtain ⟨a, t⟩ := x
          cases strict <;> cases t <;>
            simp [permitted, barRule, plainRule, Prod.ext_iff] at hp hplain hbar ⊢ <;> omega

private def remarkWord : (n : ℕ) → (Fin n → SignedEntry) → (Fin n → SignedEntry)
  | 0, e => e
  | n + 1, e => appendEntry (remarkWord n (Fin.init e))
      (remark (extrema n (Fin.init e)) (e (Fin.last n)))

@[simp] private theorem remarkWord_append {n : ℕ} (e : Fin n → SignedEntry)
    (x : SignedEntry) :
    remarkWord (n + 1) (appendEntry e x) =
      appendEntry (remarkWord n e) (remark (extrema n e) x) := by
  simp [remarkWord, appendEntry]

private theorem remarkWord_valid (strict : Bool) {n : ℕ} (e : Fin n → SignedEntry)
    (hb : bounded e) (hp : validPairs strict e) :
    bounded (remarkWord n e) ∧ validPairs (!strict) (remarkWord n e) ∧
      extrema n (remarkWord n e) = extrema n e := by
  induction n with
  | zero => exact ⟨hb, fun i => i.elim0, rfl⟩
  | succ n ih =>
      let p := Fin.init e
      let x := e (Fin.last n)
      have he : appendEntry p x = e := appendEntry_init e
      rw [← he] at hb hp ⊢
      obtain ⟨hpb, hxb⟩ := (bounded_append p x).mp hb
      obtain ⟨hpp, hxp⟩ := (validPairs_append strict p x).mp hp
      obtain ⟨hqb, hqp, hqs⟩ := ih p hpb hpp
      have hpr := extrema_records strict p hpp
      have hqr := extrema_records (!strict) (remarkWord n p) hqp
      rw [hqs] at hqr
      obtain ⟨hb', hp', hs'⟩ := remark_step hpr hpb hxb ((permitted_iff hpr strict x).mpr hxp)
      simp only [remarkWord_append, bounded_append, validPairs_append, extrema_append, hqs]
      exact ⟨⟨hqb, hb'⟩, ⟨hqp, (permitted_iff hqr (!strict) _).mp hp'⟩, hs'⟩

private theorem remarkWord_twice (strict : Bool) {n : ℕ} (e : Fin n → SignedEntry)
    (hb : bounded e) (hp : validPairs strict e) : remarkWord n (remarkWord n e) = e := by
  induction n with
  | zero => rfl
  | succ n ih =>
      let p := Fin.init e
      let x := e (Fin.last n)
      have he : appendEntry p x = e := appendEntry_init e
      rw [← he] at hb hp ⊢
      have hpb := ((bounded_append p x).mp hb).1
      have hpp := ((validPairs_append strict p x).mp hp).1
      simp only [remarkWord_append, (remarkWord_valid strict p hpb hpp).2.2,
        remark_twice, ih p hpb hpp]

private def remarkEquiv (n : ℕ) :
    {e : Fin n → SignedEntry // bounded e ∧ validPairs true e} ≃
      {e : Fin n → SignedEntry // bounded e ∧ validPairs false e} where
  toFun e := ⟨remarkWord n e.1, (remarkWord_valid true e.1 e.2.1 e.2.2).1,
    (remarkWord_valid true e.1 e.2.1 e.2.2).2.1⟩
  invFun e := ⟨remarkWord n e.1, (remarkWord_valid false e.1 e.2.1 e.2.2).1,
    (remarkWord_valid false e.1 e.2.1 e.2.2).2.1⟩
  left_inv e := Subtype.ext (remarkWord_twice true e.1 e.2.1 e.2.2)
  right_inv e := Subtype.ext (remarkWord_twice false e.1 e.2.1 e.2.2)

private def forbidden (strict : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, strict⟩}

private theorem forbidden_iff (strict : Bool) (x y : SignedEntry) :
    (∀ p ∈ forbidden strict, ¬ (compare x.1 y.1 = p.ord ∧ x.2 = p.bar₁ ∧ y.2 = p.bar₂)) ↔
      pairRule strict x y := by
  obtain ⟨a, u⟩ := x
  obtain ⟨b, v⟩ := y
  cases strict <;> cases u <;> cases v <;>
    simp [forbidden, pairRule, barRule, plainRule, Nat.compare_eq_lt,
      Nat.compare_eq_gt] <;> omega

private theorem validPairs_iff (strict : Bool) {n : ℕ} (e : Fin n → SignedEntry) :
    validPairs strict e ↔ ∀ p ∈ forbidden strict, ¬ SignedInvSeqContains e p := by
  constructor
  · intro h p hp hc
    obtain ⟨i, j, hij, hpair⟩ := (signedInvSeqContains_iff e p).mp hc
    exact (forbidden_iff strict (e i) (e j)).mpr (h i j hij) p hp hpair
  · intro h i j hij
    refine (forbidden_iff strict (e i) (e j)).mp ?_
    intro p hp hpair
    exact h p hp ((signedInvSeqContains_iff e p).mpr ⟨i, j, hij, hpair⟩)

private def avoiderEquiv (strict : Bool) (n : ℕ) :
    {e : Fin n → SignedEntry // bounded e ∧ validPairs strict e} ≃
      {e : Fin n → SignedEntry // (∀ i, (e i).1 ≤ i) ∧
        ∀ p ∈ forbidden strict, ¬ SignedInvSeqContains e p} :=
  Equiv.subtypeEquivRight fun e => and_congr_right fun _ => validPairs_iff strict e

/-- **Mansour–Safadi Lemma 7.** Write $\bar{I}_n(B)$ for the set of signed inversion
sequences of length $n$ that avoid every length-2 signed pattern in $B$, where a pattern is
one of $00$, $01$, $10$ with a bar over each barred letter. Then for every $n \ge 0$,
$|\bar{I}_n(\{\bar{1}0, \bar{0}\bar{1}, \bar{0}\bar{0}\})| =
|\bar{I}_n(\{\bar{1}0, \bar{0}\bar{1}, \bar{0}0\})|$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 7 (`integers-2026-A74-lem-7`). -/
public theorem signedInvSeq_wilf_b10_b0b1_b0b0 :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.eq, true, false⟩} := by
  funext n
  change signedInvAvoidCount (forbidden true) n = signedInvAvoidCount (forbidden false) n
  rw [signedInvAvoidCount_eq_card, signedInvAvoidCount_eq_card]
  exact Nat.card_congr ((avoiderEquiv true n).symm.trans
    ((remarkEquiv n).trans (avoiderEquiv false n)))

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.Regular

/-! # Deciding and witnessing exact-length suffix extensions -/

@[expose] public section

namespace Cslib.Decidability

open Computability Cslib.Automata

variable {α : Type*} [FinEnum α]

/-- **Bounded suffix scan.** Among the first $n$ entries of a candidate list, return the last
entry passing the test, or none if there is no such entry. -/
def scanSuffixCandidates {β : Type*} (test : β → Bool) (words : List β) : ℕ → Option β
  | 0 => none
  | n + 1 => (words[n]?).elim (scanSuffixCandidates test words n) fun v =>
      if test v then some v else scanSuffixCandidates test words n

private theorem scan_spec {β : Type*} (test : β → Bool) (words : List β) (n : ℕ) :
    (∀ v ∈ scanSuffixCandidates test words n, v ∈ words ∧ test v = true) ∧
    (scanSuffixCandidates test words n = none ↔
      ∀ i < n, ∀ v, words[i]? = some v → test v = false) := by
  induction n with
  | zero => simp [scanSuffixCandidates]
  | succ n ih =>
    rw [scanSuffixCandidates]
    cases hw : words[n]? with
    | none =>
      simp only [Option.elim_none]
      refine ⟨ih.1, ih.2.trans ?_⟩
      constructor
      · intro h i hi v hv
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact h i hi v hv
        · simp [hw] at hv
      · exact fun h i hi => h i (by omega)
    | some v =>
      simp only [Option.elim_some]
      cases ht : test v with
      | true =>
        simp only [ite_true, Option.mem_some_iff, Option.some_ne_none, false_iff]
        constructor
        · rintro _ rfl
          exact ⟨List.mem_of_getElem? hw, ht⟩
        · intro h
          have := h n (by omega) v hw
          simp [ht] at this
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine ⟨ih.1, ih.2.trans ?_⟩
        constructor
        · intro h i hi u hu
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact h i hi u hu
          · cases hw.symm.trans hu; exact ht
        · exact fun h i hi => h i (by omega)

/-- **Searching for a suffix of prescribed length.** Given a Boolean test $F$ and a length
function $b$, on input $x$ this search returns a word $y$ of length $b(x)$ with $F(xy)$ true if
one exists, and returns no word otherwise. The alphabet is given with a finite enumeration.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 7.7(4), p. 277, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, for the
binary yes/no problem with $b(x)=|x|$; the witness search and length parameter are given here. -/
def suffixWitness (b : List α → ℕ) (F : List α → Bool) (x : List α) : Option (List α) :=
  let ys := EncodedDFA.wordsOfLength (α := α) (b x)
  scanSuffixCandidates (fun y => F (x ++ y)) ys ys.length

/-- **Correctness of suffix search.** A returned suffix $y$ has the required length $b(x)$
and passes the test on $xy$. No suffix is returned exactly when every suffix of that length
fails the test.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 7.7(4), p. 277, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, for the
binary equal-length existence predicate; the witness specification is proved here. -/
theorem suffixWitness_spec (b : List α → ℕ) (F : List α → Bool) (x : List α) :
    (∀ y ∈ suffixWitness b F x, y.length = b x ∧ F (x ++ y) = true) ∧
    (suffixWitness b F x = none ↔ ∀ y, y.length = b x → F (x ++ y) = false) := by
  let ys := EncodedDFA.wordsOfLength (α := α) (b x)
  have h := scan_spec (fun y => F (x ++ y)) ys ys.length
  refine ⟨fun y hy => ⟨EncodedDFA.mem_wordsOfLength.mp (h.1 y hy).1, (h.1 y hy).2⟩, h.2.trans ?_⟩
  constructor
  · intro hi y hy
    have hmem : y ∈ ys := EncodedDFA.mem_wordsOfLength.mpr hy
    obtain ⟨i, hv⟩ := List.mem_iff_getElem?.mp hmem
    exact hi i (List.getElem?_eq_some_iff.mp hv).1 y hv
  · intro hall i _ y hv
    exact hall y (EncodedDFA.mem_wordsOfLength.mp (List.mem_of_getElem? hv))

/-- **Computability of suffix search.** On an effectively encoded, finitely enumerated alphabet,
if the length function $b$ and test $F$ are total computable functions, so is the function that
returns a successful suffix or reports that none exists.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 7.7(4), p. 277, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>, which asks
about existence of a binary suffix of length $|x|$; the general witness result is proved here. -/
theorem computable_suffixWitness [Primcodable α] {b : List α → ℕ} {F : List α → Bool}
    (hb : Computable b) (hF : Computable F) : Computable (suffixWitness b F) := by
  let ys (x : List α) := EncodedDFA.wordsOfLength (α := α) (b x)
  have hys : Computable ys := EncodedDFA.primrec_wordsOfLength.to_comp.comp hb
  apply (Computable.nat_rec (h := fun x (p : ℕ × Option (List α)) =>
    ((ys x)[p.1]?).elim p.2 (fun v => if F (x ++ v) then some v else p.2))
    (Computable.list_length.comp hys) (Computable.const none) ?_).of_eq
  · intro x
    change Nat.rec _ _ (ys x).length = scanSuffixCandidates _ (ys x) (ys x).length
    generalize (ys x).length = n
    induction n with
    | zero => rfl
    | succ n ih => simp only [scanSuffixCandidates, ih]
  · change Computable (fun q : List α × (ℕ × Option (List α)) =>
      ((ys q.1)[q.2.1]?).elim q.2.2 (fun v => if F (q.1 ++ v) then some v else q.2.2))
    have good : Computable₂ (fun (q : List α × (ℕ × Option (List α))) (v : List α) =>
        cond (F (q.1 ++ v)) (some v) q.2.2) :=
      (Computable.cond (hF.comp (Primrec.list_append.to_comp.comp
        (Computable.fst.comp Computable.fst) Computable.snd))
        (Computable.option_some.comp Computable.snd)
        (Computable.snd.comp (Computable.snd.comp Computable.fst))).to₂
    refine (Computable.option_casesOn (Computable.list_getElem?.comp (hys.comp Computable.fst)
      (Computable.fst.comp Computable.snd)) (Computable.snd.comp Computable.snd) good).of_eq ?_
    intro q
    cases e : (ys q.1)[q.2.1]? with
    | none => rfl
    | some v => cases F (q.1 ++ v) <;> simp

/-- **Deciding equal-length binary extensions.** If $F$ is a total computable Boolean test on
binary words, then it is decidable whether some word $y$ with $|y|=|x|$ has $F(xy)$ true.

Source: Boaz Barak, *Introduction to Theoretical Computer Science*, 6 December 2023,
Exercise 7.7(4), p. 277, <https://files.boazbarak.org/introtcs/lnotes_book.pdf>. -/
theorem computablePred_exists_equalLength_suffix {F : List Bool → Bool} (hF : Computable F) :
    ComputablePred fun x => ∃ y : List Bool, y.length = x.length ∧ F (x ++ y) = true := by
  let _ : FinEnum Bool := FinEnum.ofList [false, true] (fun v => by cases v <;> simp)
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun x => (suffixWitness List.length F x).isSome, ?_, ?_⟩
  · exact Primrec.option_isSome.to_comp.comp (computable_suffixWitness Computable.list_length hF)
  · funext x
    apply propext
    have h := suffixWitness_spec List.length F x
    cases e : suffixWitness List.length F x with
    | none => simpa [e] using (show ¬ ∃ y, y.length = x.length ∧ F (x ++ y) = true by
        rintro ⟨y, hy, ht⟩; simp [(h.2.mp e) y hy] at ht)
    | some y =>
      have hy := h.1 y (show y ∈ suffixWitness List.length F x by simp [e])
      simpa [e] using (show ∃ y : List Bool, y.length = x.length ∧ F (x ++ y) = true from ⟨y, hy⟩)

end Cslib.Decidability

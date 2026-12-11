/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RegularExpressions
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic

/-! # Two zero-count expressions and their possible marked positions -/

@[expose] public section

namespace MarkedZeros

open RegularExpression Finset

/-- **Separate mandatory zeros by restricted or unrestricted gaps.**
Insert $k$ literal zeros, placing a starred gap before, between, and after them. A tight gap
permits only ones; a loose gap permits either bit. Thus with two zeros the tight expression
has three one-only stars, while the loose expression has three full-alphabet stars. Bits false
and true denote zero and one respectively.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.7, p. 53, displays these two expressions with two mandatory zeros. The
construction here repeats the same literal-and-gap pattern any natural number of times. -/
def expression (loose : Bool) : ℕ → RegularExpression Bool
  | 0 => (if loose then char false + char true else char true).star
  | k+1 => (if loose then char false + char true else char true).star *
      (char false * expression loose k)

private theorem gap (b : Bool) (w : List Bool) :
    w ∈ (expression b 0).matches' ↔ b = true ∨ w.count false = 0 := by
  change w ∈ (if b then char false + char true else char true).star.matches' ↔ _
  rw [matches'_star,Language.mem_kstar]
  constructor
  · rintro ⟨ss,rfl,hs⟩
    cases b with
    | true => exact Or.inl rfl
    | false =>
      right
      induction ss with
      | nil => rfl
      | cons s ss ih =>
        obtain rfl : s = [true] := hs s List.mem_cons_self
        simpa using ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))
  · intro h
    refine ⟨w.map (fun c => [c]),?_,?_⟩
    · induction w with
      | nil => rfl
      | cons c w ih =>
        apply congrArg (c :: ·)
        exact ih (h.imp_right fun hz => by
          have hz' : w.count false = 0 ∧ c = true := by simpa [List.count_cons] using hz
          exact hz'.1)
    · intro u hu
      obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hu
      cases b with
      | true => cases c <;> first | exact Or.inl rfl | exact Or.inr rfl
      | false =>
        have hn : false ∉ w := List.count_eq_zero.mp (h.resolve_left (by decide))
        cases c <;> first | rfl | exact (hn hc).elim

private theorem firstZero (w : List Bool) (h : false ∈ w) :
    ∃ p s, w = p ++ false::s ∧ p.count false = 0 := by
  induction w with
  | nil => simp at h
  | cons c w ih =>
    cases c with
    | false => exact ⟨[],w,rfl,rfl⟩
    | true =>
      obtain ⟨p,s,rfl,hp⟩ := ih (by simpa using h)
      exact ⟨true::p,s,rfl,by simpa using hp⟩

/-- **The same number of literal zeros implements equality or a lower bound.**
For every binary word and every $k$, the tight expression matches precisely when the zero
count equals $k$, and the loose expression matches precisely when the count is at least $k$.
For $k=0$, the first expression excludes every zero and the second accepts every word.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.7, p. 53, identifies the exact-two and at-least-two languages of the
respective expressions. The equivalences here give the semantics uniformly in the number of
required zero letters. -/
theorem matches_iff (b : Bool) (k : ℕ) (w : List Bool) :
    w ∈ (expression b k).matches' ↔ if b then k ≤ w.count false else k = w.count false := by
  induction k generalizing w with
  | zero => rw [gap]; cases b <;> simp [eq_comm (a := 0)]
  | succ k ih =>
    change w ∈ (expression b 0).matches' * ((char false).matches' * (expression b k).matches') ↔ _
    constructor
    · intro hw
      obtain ⟨p,hp,t,ht,rfl⟩ := Language.mem_mul.mp hw
      obtain ⟨z,hz,s,hs,rfl⟩ := Language.mem_mul.mp ht
      obtain rfl : z = [false] := hz
      rw [gap] at hp; rw [ih] at hs
      simp only [List.singleton_append,List.count_append,List.count_cons_self]
      cases b <;> simp_all; omega
    · intro hw
      have hpos : 0 < w.count false := by cases b <;> simp at hw <;> omega
      have hn : false ∈ w := List.count_pos_iff.mp hpos
      obtain ⟨p,s,rfl,hp⟩ := firstZero w hn
      refine Language.mem_mul.mpr ⟨p,(gap _ _).mpr (Or.inr hp),_,
        Language.mem_mul.mpr ⟨[false],rfl,s,(ih _).mpr ?_,rfl⟩,rfl⟩
      cases b <;> simp_all

/-- **Possible placements of the mandatory zero positions.**
In a loose expression choose $k$ positions actually carrying zero; all unchosen letters are
admitted in the intervening gaps. In a tight expression every zero must also be selected.
A placement records only literal positions, not syntax-tree nodes or a parser's backtracking
steps. Increasing order is supplied by the positions in the word.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.7, p. 53, displays the contrasting gap alphabets. This finite-set
representation of their literal placements is introduced here. -/
def placements (b : Bool) (k : ℕ) (w : List Bool) : Finset (Finset (Fin w.length)) :=
  let Z := univ.filter fun i : Fin w.length => w[i.val] = false
  (Z.powersetCard k).filter fun S => b = true ∨ S = Z

private theorem zeroCard (w : List Bool) :
    (univ.filter fun i : Fin w.length => w[i.val] = false).card = w.count false := by
  induction w with
  | nil => decide
  | cons c w ih =>
    let Z := univ.filter fun i : Fin w.length => w[i.val] = false
    let S := univ.filter fun i : Fin (w.length+1) => (c::w)[i.val] = false
    let emb := Fin.succEmb w.length
    have he : S = (if c then ∅ else {0}) ∪ Z.map emb := by
      ext i
      cases i using Fin.cases with
      | zero => cases c <;> simp [S,Z,emb]
      | succ j => cases c <;> simp [S,Z,emb]
    have hd : Disjoint (if c then ∅ else {0}) (Z.map emb) := by
      cases c <;> simp [Z,emb]
    change S.card = _
    rw [he,card_union_of_disjoint hd,card_map]
    change _ + (univ.filter fun i : Fin w.length => w[i.val] = false).card = _
    rw [ih]; cases c <;> simp [Nat.add_comm]

/-- **Literal-placement counts distinguish the two gap conventions.**
If a word contains $m$ zeros, a loose expression has $\binom{m}{k}$ placements. Its tight
counterpart has one placement for $k=m$ and none otherwise. In either convention, a placement
exists exactly when the native regular expression matches the word.

Source: Anil Maheshwari and Michiel Smid,
[*Introduction to Theory of Computation*](https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf),
29 August 2024, §2.7, p. 53, gives the two languages via their expressions. The placement
counts are derived from the positions of the required literals, not asserted by the text. -/
theorem placement_spec (b : Bool) (k : ℕ) (w : List Bool) :
    (placements b k w).card = (if b then (w.count false).choose k else
      if k = w.count false then 1 else 0) ∧
    ((placements b k w).Nonempty ↔ w ∈ (expression b k).matches') := by
  let Z := univ.filter fun i : Fin w.length => w[i.val] = false
  have hc : Z.card = w.count false := zeroCard w
  have tight : placements false k w = if k = Z.card then {Z} else ∅ := by
    ext s
    simp only [placements,Bool.false_eq_true,false_or,mem_filter,mem_powersetCard]
    change (s ⊆ Z ∧ s.card = k) ∧ s = Z ↔ _
    split_ifs with h
    · simp only [mem_singleton, and_iff_right_iff_imp]
      intro e; subst s; simp [h]
    · simp only [notMem_empty,iff_false]
      rintro ⟨⟨_,hk⟩,rfl⟩; exact h hk.symm
  have count : (placements b k w).card = (if b then (w.count false).choose k else
      if k = w.count false then 1 else 0) := by
    cases b
    · rw [tight,hc]; split_ifs <;> simp_all
    · simp [placements,card_powersetCard,zeroCard]
  refine ⟨count,?_⟩
  rw [← card_pos,count,matches_iff]
  cases b
  · by_cases h : k = w.count false <;> simp [h]
  · simp only [ite_true]
    exact ⟨fun h => by_contra fun hn => (Nat.ne_of_gt h) (Nat.choose_eq_zero_of_lt (by omega)),
      Nat.choose_pos⟩

end MarkedZeros

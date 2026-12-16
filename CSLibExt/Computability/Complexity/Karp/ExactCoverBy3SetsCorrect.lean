/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.CliqueCorrect
public import CSLibExt.Computability.Complexity.Karp.ExactCoverBy3Sets
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# 3SAT to EXACT COVER BY 3-SETS: correctness

Correctness of the reduction `reduceX3C` of `Karp.ExactCoverBy3Sets`: for every bit string `x`,
`exactCoverBy3SetsDec (reduceX3C x) = sat3Dec x` (`exactCoverBy3SetsDec_reduceX3C`). Every
instance the reduction produces is well formed, has `q ≥ 1`, and covers each element of its
universe by at least one triple; `q` is at most `|x| + 2` and the number of triples at most
`|x|² + |x| + 3`.

The proof goes through an abstract form of the construction (`ExactCoverGadget`): points and rows
indexed by occurrences, clauses and fillers, with the cycles of occurrences of the variables as a
bijection `next`. A cover gives each occurrence a value, constant along `next`, under which each
clause has a true literal (`values_of_covers`); conversely such values, one true occurrence per
clause and a bijection between the fillers and the remaining occurrences give a cover
(`covers_selection`). The construction and its proof are derived here.
-/

@[expose] public section

namespace Cslib.Complexity.Karp

open Cslib.CookLevin Cslib.Logic.LegacyPL
open MetaMathlibExt.Complexity.NPComplete.ExactCoverBy3Sets

namespace ExactCoverGadget

/-- **Points of the abstract construction.** For types $O$ of occurrences, $C$ of clauses and
$W$ of fillers: a shared control point and an own control point for each occurrence, two tokens
$(o, \mathrm{false})$ and $(o, \mathrm{true})$ for each occurrence $o$, two points for each
clause and two points for each filler.

Source: derived here. -/
inductive Point (O C W : Type) where
  | shared (o : O)
  | own (o : O)
  | token (o : O) (b : Bool)
  | clauseX (c : C)
  | clauseY (c : C)
  | wasteX (w : W)
  | wasteY (w : W)
  deriving DecidableEq

/-- **Rows of the abstract construction.** For types $O$ of occurrences and $W$ of fillers: a
variable row for each occurrence and value, a clause row for each occurrence, and a filler row for
each filler, occurrence and value.

Source: derived here. -/
inductive Row (O W : Type) where
  | var (o : O) (b : Bool)
  | clause (o : O)
  | waste (w : W) (o : O) (b : Bool)
  deriving DecidableEq

variable {O C W : Type}

/-- **Points of a row.** Given a map $\mathrm{next}$ on occurrences, the clause of each
occurrence and the polarity of each occurrence: the variable row $(o, b)$ holds the shared point
of $\mathrm{next}(o)$ if $b$ is true and of $o$ otherwise, the own point of $o$ and the token
$(o, \lnot b)$; the clause row of $o$ holds the two points of its clause and the token of $o$ for
its polarity; the filler row $(w, o, b)$ holds the two points of $w$ and the token $(o, b)$.

Source: derived here. -/
def rowPoints (next : O → O) (clause : O → C) (pol : O → Bool) :
    Row O W → List (Point O C W)
  | .var o b => [.shared (if b then next o else o), .own o, .token o (!b)]
  | .clause o => [.clauseX (clause o), .clauseY (clause o), .token o (pol o)]
  | .waste w o b => [.wasteX w, .wasteY w, .token o b]

/-- **Exact covers in the abstract construction.** A set of rows, given by a predicate on rows,
is an exact cover when every point lies in exactly one selected row.

Source: derived here. -/
def Covers (next : O → O) (clause : O → C) (pol : O → Bool) (sel : Row O W → Prop) : Prop :=
  ∀ p, ∃! r, sel r ∧ p ∈ rowPoints next clause pol r

variable {next : O → O} {clause : O → C} {pol : O → Bool}

private theorem mem_rowPoints_own {o : O} {r : Row O W} :
    Point.own o ∈ rowPoints next clause pol r ↔ ∃ b, r = .var o b := by
  cases r <;> simp [rowPoints, eq_comm]

private theorem mem_rowPoints_shared {o : O} {r : Row O W} :
    Point.shared o ∈ rowPoints next clause pol r ↔
      r = .var o false ∨ ∃ o', next o' = o ∧ r = .var o' true := by
  cases r with
  | var o' b => cases b <;> simp [rowPoints, eq_comm]
  | clause o' => simp [rowPoints]
  | waste w o' b => simp [rowPoints]

private theorem mem_rowPoints_token {o : O} {b : Bool} {r : Row O W} :
    Point.token o b ∈ rowPoints next clause pol r ↔
      r = .var o (!b) ∨ (r = .clause o ∧ pol o = b) ∨ ∃ w, r = .waste w o b := by
  cases r with
  | var o' b' =>
    simp only [rowPoints, List.mem_cons, List.not_mem_nil, reduceCtorEq, Point.token.injEq,
      Row.var.injEq, false_or, or_false, false_and, exists_false]
    constructor
    · rintro ⟨rfl, rfl⟩
      simp
    · rintro ⟨rfl, rfl⟩
      simp
  | clause o' =>
    simp only [rowPoints, List.mem_cons, List.not_mem_nil, reduceCtorEq, Point.token.injEq,
      Row.clause.injEq, false_or, or_false, exists_false]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  | waste w o' b' => simp [rowPoints, eq_comm]

private theorem mem_rowPoints_clauseX {c : C} {r : Row O W} :
    Point.clauseX c ∈ rowPoints next clause pol r ↔ ∃ o, r = .clause o ∧ clause o = c := by
  cases r <;> simp [rowPoints, eq_comm]

private theorem mem_rowPoints_clauseY {c : C} {r : Row O W} :
    Point.clauseY c ∈ rowPoints next clause pol r ↔ ∃ o, r = .clause o ∧ clause o = c := by
  cases r <;> simp [rowPoints, eq_comm]

private theorem mem_rowPoints_wasteX {w : W} {r : Row O W} :
    Point.wasteX w ∈ rowPoints next clause pol r ↔ ∃ o b, r = .waste w o b := by
  cases r <;> simp [rowPoints, eq_comm]

private theorem mem_rowPoints_wasteY {w : W} {r : Row O W} :
    Point.wasteY w ∈ rowPoints next clause pol r ↔ ∃ o b, r = .waste w o b := by
  cases r <;> simp [rowPoints, eq_comm]

private theorem rowPoints_injective : Function.Injective (rowPoints (W := W) next clause pol) := by
  intro r r' h
  cases r <;> cases r' <;> simp [rowPoints] at h ⊢
  all_goals grind

private theorem rowPoints_nodup (r : Row O W) : (rowPoints next clause pol r).Nodup := by
  cases r <;> simp [rowPoints]

/-- **Soundness of the abstract construction.** If $\mathrm{next}$ is injective, an exact cover
gives every occurrence a value, the same at $o$ and $\mathrm{next}(o)$, such that every clause has
an occurrence whose value is its polarity.

Source: derived here. -/
theorem values_of_covers (hnext : Function.Injective next) {sel : Row O W → Prop}
    (h : Covers next clause pol sel) :
    ∃ value : O → Bool, (∀ o, value (next o) = value o) ∧
      ∀ c, ∃ o, clause o = c ∧ value o = pol o := by
  have hex (o : O) : ∃ b, sel (.var o b) := by
    obtain ⟨r, ⟨hr, hp⟩, -⟩ := h (.own o)
    obtain ⟨b, rfl⟩ := mem_rowPoints_own.1 hp
    exact ⟨b, hr⟩
  choose value hvalue using hex
  have two {p : Point O C W} {r r' : Row O W} (hr : sel r)
      (hp : p ∈ rowPoints next clause pol r) (hr' : sel r')
      (hp' : p ∈ rowPoints next clause pol r') : r = r' := by
    obtain ⟨s, -, hs⟩ := h p
    exact (hs r ⟨hr, hp⟩).trans (hs r' ⟨hr', hp'⟩).symm
  refine ⟨value, fun o => ?_, fun c => ?_⟩
  · obtain ⟨r, ⟨hr, hp⟩, -⟩ := h (.shared (next o))
    rcases mem_rowPoints_shared.1 hp with rfl | ⟨o', ho', rfl⟩
    · have e1 : value (next o) = false := by
        have := two (p := .own (next o)) (hvalue (next o)) (by simp [rowPoints]) hr
          (by simp [rowPoints])
        simpa using this
      rw [e1]
      cases hv : value o
      · rfl
      · have := two (p := .shared (next o)) (hv ▸ hvalue o) (by simp [rowPoints]) hr
          (by simp [rowPoints])
        simp at this
    · have ho : o' = o := hnext ho'
      subst ho
      have e1 : value o' = true := by
        have := two (p := .own o') (hvalue o') (by simp [rowPoints]) hr (by simp [rowPoints])
        simpa using this
      rw [e1]
      cases hv : value (next o')
      · have := two (p := .shared (next o')) (hv ▸ hvalue (next o')) (by simp [rowPoints]) hr
          (by simp [rowPoints])
        simp at this
      · rfl
  · obtain ⟨r, ⟨hr, hp⟩, -⟩ := h (.clauseX c)
    obtain ⟨o, rfl, hc⟩ := mem_rowPoints_clauseX.1 hp
    refine ⟨o, hc, ?_⟩
    by_contra hne
    have hv : value o = !pol o := by
      cases hx : value o <;> cases hy : pol o <;> simp_all
    have := two (p := .token o (pol o)) (hvalue o) (by simp [rowPoints, hv]) hr
      (by simp [rowPoints])
    simp at this

/-- **Rows selected by values.** Given a value for each occurrence, an occurrence for each clause
and an occurrence for each filler: the variable row $(o, b)$ is selected when $b$ is the value of
$o$; the clause row of $o$ when $o$ is the occurrence of some clause; the filler row $(w, o, b)$
when $o$ is the occurrence of $w$ and $b$ the value of $o$.

Source: derived here. -/
def selection (value : O → Bool) (pick : C → O) (waste : W → O) : Row O W → Prop
  | .var o b => b = value o
  | .clause o => ∃ c, pick c = o
  | .waste w o b => waste w = o ∧ b = value o

/-- **Completeness of the abstract construction.** Let $\mathrm{next}$ be a bijection and
assign each occurrence a value, the same at $o$ and $\mathrm{next}(o)$. If each clause $c$ has an
occurrence $\mathrm{pick}(c)$ of $c$ whose value is its polarity, and an injective map sends the
fillers onto the occurrences that are not picked, the selected rows form an exact cover.

Source: derived here. -/
theorem covers_selection (hinj : Function.Injective next) (hsurj : Function.Surjective next)
    {value : O → Bool} (hvalue : ∀ o, value (next o) = value o)
    {pick : C → O} (hpick : ∀ c, clause (pick c) = c)
    (htrue : ∀ c, value (pick c) = pol (pick c))
    {waste : W → O} (hwinj : Function.Injective waste)
    (hwaste : ∀ o, (∃ w, waste w = o) ↔ ¬∃ c, pick c = o) :
    Covers next clause pol (selection value pick waste) := by
  intro p
  cases p with
  | shared p =>
    obtain ⟨o, rfl⟩ := hsurj p
    cases hv : value o with
    | false =>
      have hn : value (next o) = false := (hvalue o).trans hv
      refine ⟨.var (next o) false, ⟨hn.symm, by simp [rowPoints]⟩, ?_⟩
      rintro r ⟨hs, hp⟩
      rcases mem_rowPoints_shared.1 hp with rfl | ⟨o', ho', rfl⟩
      · rfl
      · have ho : o' = o := hinj ho'
        subst ho
        simp [selection, hv] at hs
    | true =>
      refine ⟨.var o true, ⟨hv.symm, by simp [rowPoints]⟩, ?_⟩
      rintro r ⟨hs, hp⟩
      rcases mem_rowPoints_shared.1 hp with rfl | ⟨o', ho', rfl⟩
      · simp [selection, hvalue, hv] at hs
      · rw [hinj ho']
  | own o =>
    refine ⟨.var o (value o), ⟨rfl, by simp [rowPoints]⟩, ?_⟩
    rintro r ⟨hs, hp⟩
    obtain ⟨b, rfl⟩ := mem_rowPoints_own.1 hp
    simp only [selection] at hs
    rw [hs]
  | token o b =>
    by_cases hb : b = value o
    · subst hb
      by_cases hpk : ∃ c, pick c = o
      · obtain ⟨c, rfl⟩ := hpk
        refine ⟨.clause (pick c), ⟨⟨c, rfl⟩, by simp [rowPoints, htrue]⟩, ?_⟩
        rintro r ⟨hs, hp⟩
        rcases mem_rowPoints_token.1 hp with rfl | ⟨rfl, -⟩ | ⟨w, rfl⟩
        · simp [selection] at hs
        · rfl
        · exact absurd ⟨c, rfl⟩ ((hwaste _).1 ⟨w, hs.1⟩)
      · obtain ⟨w, rfl⟩ := (hwaste o).2 hpk
        refine ⟨.waste w (waste w) (value (waste w)), ⟨⟨rfl, rfl⟩, by simp [rowPoints]⟩, ?_⟩
        rintro r ⟨hs, hp⟩
        rcases mem_rowPoints_token.1 hp with rfl | ⟨rfl, -⟩ | ⟨w', rfl⟩
        · simp [selection] at hs
        · exact absurd hs hpk
        · obtain ⟨hw, -⟩ := hs
          rw [hwinj hw]
    · have hb' : b = !value o := by
        cases b <;> cases hv : value o <;> simp_all
      subst hb'
      refine ⟨.var o (value o), ⟨rfl, by simp [rowPoints]⟩, ?_⟩
      rintro r ⟨hs, hp⟩
      rcases mem_rowPoints_token.1 hp with rfl | ⟨rfl, hpol⟩ | ⟨w, rfl⟩
      · simp
      · obtain ⟨c, rfl⟩ := hs
        have := (htrue c).trans hpol
        simp at this
      · simp [selection] at hs
  | clauseX c =>
    refine ⟨.clause (pick c), ⟨⟨c, rfl⟩, by simp [rowPoints, hpick]⟩, ?_⟩
    rintro r ⟨hs, hp⟩
    obtain ⟨o, rfl, hco⟩ := mem_rowPoints_clauseX.1 hp
    obtain ⟨c', rfl⟩ := hs
    rw [hpick] at hco
    rw [hco]
  | clauseY c =>
    refine ⟨.clause (pick c), ⟨⟨c, rfl⟩, by simp [rowPoints, hpick]⟩, ?_⟩
    rintro r ⟨hs, hp⟩
    obtain ⟨o, rfl, hco⟩ := mem_rowPoints_clauseY.1 hp
    obtain ⟨c', rfl⟩ := hs
    rw [hpick] at hco
    rw [hco]
  | wasteX w =>
    refine ⟨.waste w (waste w) (value (waste w)), ⟨⟨rfl, rfl⟩, by simp [rowPoints]⟩, ?_⟩
    rintro r ⟨hs, hp⟩
    obtain ⟨o, b, rfl⟩ := mem_rowPoints_wasteX.1 hp
    obtain ⟨rfl, rfl⟩ := hs
    rfl
  | wasteY w =>
    refine ⟨.waste w (waste w) (value (waste w)), ⟨⟨rfl, rfl⟩, by simp [rowPoints]⟩, ?_⟩
    rintro r ⟨hs, hp⟩
    obtain ⟨o, b, rfl⟩ := mem_rowPoints_wasteY.1 hp
    obtain ⟨rfl, rfl⟩ := hs
    rfl

end ExactCoverGadget

open ExactCoverGadget

/-! ### Occurrences -/

section Occurrences

variable (φ : CNF)

/-- **Entries of the occurrence list.** For a CNF formula $\varphi$ and a position $o$ below its
number of literal occurrences, the $o$-th entry of the occurrence list of $\varphi$ is the triple of
the clause index, the variable and the polarity of occurrence $o$.

Source: derived here. -/
theorem getElem_occs {o : ℕ} (ho : o < (occs φ).length) :
    (occs φ)[o] = (occClause φ o, occVar φ o, occPol φ o) := by
  simp only [occClause, occVar, occPol, List.getD_eq_getElem _ _ ho]

/-- **Clause indices are in range.** For a CNF formula $\varphi$ with $m$ clauses and a position
$o$ below its number of literal occurrences, the clause index of occurrence $o$ is less than $m$.

Source: derived here. -/
theorem occClause_lt {o : ℕ} (ho : o < (occs φ).length) : occClause φ o < φ.length := by
  have h := (mem_occs (φ := φ)).1 (List.getElem_mem ho)
  rw [getElem_occs φ ho] at h
  exact h.1

/-- **An occurrence lies in its clause.** For a CNF formula $\varphi$ and a position $o$ below its
number of literal occurrences, the literal formed by the variable and the polarity of occurrence
$o$ belongs to the clause of $\varphi$ whose index is the clause index of $o$.

Source: derived here. -/
theorem mem_getElem_occClause {o : ℕ} (ho : o < (occs φ).length) :
    (occVar φ o, occPol φ o) ∈ φ[occClause φ o]'(occClause_lt φ ho) := by
  have h := (mem_occs (φ := φ)).1 (List.getElem_mem ho)
  rw [getElem_occs φ ho] at h
  exact h.2

/-- **Every literal of a clause is an occurrence.** For a CNF formula $\varphi$, an index $j$ of one
of its clauses and a literal $l$ of that clause, some position $o$ below the number of literal
occurrences of $\varphi$ has clause index $j$, the variable of $l$ as its variable and the
polarity of $l$ as its polarity.

Source: derived here. -/
theorem exists_occ_of_mem {j : ℕ} (hj : j < φ.length) {l : ℕ × Bool} (hl : l ∈ φ[j]) :
    ∃ o, o < (occs φ).length ∧ occClause φ o = j ∧ occVar φ o = l.1 ∧ occPol φ o = l.2 := by
  have hmem : (j, l.1, l.2) ∈ occs φ := (mem_occs (φ := φ)).2 ⟨hj, by simpa using hl⟩
  obtain ⟨o, ho, he⟩ := List.getElem_of_mem hmem
  rw [getElem_occs φ ho] at he
  simp only [Prod.mk.injEq] at he
  exact ⟨o, ho, he.1, he.2.1, he.2.2⟩

/-- **Number of literal occurrences.** For a CNF formula $\varphi$, the number of its literal
occurrences is the sum of the lengths of its clauses.

Source: derived here. -/
theorem length_occs : (occs φ).length = (φ.map List.length).sum := by
  simp only [occs, List.length_flatMap, List.length_map]
  rw [show (fun p : CNFClause × ℕ => p.1.length) = List.length ∘ Prod.fst from rfl,
    ← List.map_map, List.zipIdx_map_fst]

end Occurrences

/-! ### The cycle of occurrences of a variable -/

section Cycle

/-- The successor of `o` in the list `l`, cyclically; `nextOcc` is this successor in the list of
positions of the variable of `o`. -/
private def cyc (l : List ℕ) (o : ℕ) : ℕ := l.getD ((l.idxOf o + 1) % l.length) o

private theorem nextOcc_eq_cyc (φ : CNF) (o : ℕ) :
    nextOcc φ o = cyc (varPositions φ (occVar φ o)) o := rfl

private theorem cyc_eq {l : List ℕ} {o : ℕ} (ho : o ∈ l) :
    cyc l o = l[(l.idxOf o + 1) % l.length]'(Nat.mod_lt _ (List.length_pos_of_mem ho)) :=
  List.getD_eq_getElem _ _ _

private theorem cyc_mem {l : List ℕ} {o : ℕ} (ho : o ∈ l) : cyc l o ∈ l := by
  rw [cyc_eq ho]
  exact List.getElem_mem _

private theorem succ_mod_inj {a b n : ℕ} (ha : a < n) (hb : b < n)
    (h : (a + 1) % n = (b + 1) % n) : a = b := by
  have key : ∀ c, c < n → (c + 1) % n = if c + 1 = n then 0 else c + 1 := by
    intro c hc
    split_ifs with h1
    · rw [h1, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [key a ha, key b hb] at h
  split_ifs at h <;> omega

private theorem cyc_inj {l : List ℕ} (hl : l.Nodup) {o o' : ℕ} (ho : o ∈ l) (ho' : o' ∈ l)
    (h : cyc l o = cyc l o') : o = o' := by
  rw [cyc_eq ho, cyc_eq ho', hl.getElem_inj_iff] at h
  exact (List.idxOf_inj ho).1
    (succ_mod_inj (List.idxOf_lt_length_of_mem ho) (List.idxOf_lt_length_of_mem ho') h)

private theorem cyc_getElem {l : List ℕ} (hl : l.Nodup) {t : ℕ} (ht : t + 1 < l.length) :
    cyc l l[t] = l[t + 1] := by
  rw [cyc_eq (List.getElem_mem _)]
  simp only [hl.idxOf_getElem, Nat.mod_eq_of_lt ht]

variable (φ : CNF)

/-- **Membership in the positions of a variable.** For a CNF formula $\varphi$ with $L$ literal
occurrences and natural numbers $x$ and $o$, $o$ is a position of variable $x$ exactly when
$o < L$ and occurrence $o$ has variable $x$.

Source: derived here. -/
theorem mem_varPositions {x o : ℕ} :
    o ∈ varPositions φ x ↔ o < (occs φ).length ∧ occVar φ o = x := by
  simp [varPositions]

/-- **The positions of a variable are distinct.** For a CNF formula $\varphi$ and a natural number
$x$, the list of positions of the occurrences of variable $x$ has no repetitions.

Source: derived here. -/
theorem nodup_varPositions (x : ℕ) : (varPositions φ x).Nodup :=
  List.nodup_range.filter _

/-- **An occurrence is a position of its variable.** For a CNF formula $\varphi$ and a position $o$
below its number of literal occurrences, $o$ is a position of the variable of occurrence $o$.

Source: derived here. -/
theorem mem_varPositions_self {o : ℕ} (ho : o < (occs φ).length) :
    o ∈ varPositions φ (occVar φ o) :=
  (mem_varPositions φ).2 ⟨ho, rfl⟩

/-- **The next occurrence has the same variable.** For a CNF formula $\varphi$ and a position $o$
below its number of literal occurrences, the next occurrence of the same variable after $o$ is a
position of the variable of occurrence $o$.

Source: derived here. -/
theorem nextOcc_mem {o : ℕ} (ho : o < (occs φ).length) :
    nextOcc φ o ∈ varPositions φ (occVar φ o) :=
  cyc_mem (mem_varPositions_self φ ho)

/-- **The next occurrence is in range.** For a CNF formula $\varphi$ with $L$ literal occurrences
and a position $o < L$, the next occurrence of the same variable after $o$ is less than $L$.

Source: derived here. -/
theorem nextOcc_lt {o : ℕ} (ho : o < (occs φ).length) : nextOcc φ o < (occs φ).length :=
  ((mem_varPositions φ).1 (nextOcc_mem φ ho)).1

/-- **The next occurrence keeps the variable.** For a CNF formula $\varphi$ and a position $o$ below
its number of literal occurrences, the next occurrence of the same variable after $o$ has the same
variable as $o$.

Source: derived here. -/
theorem occVar_nextOcc {o : ℕ} (ho : o < (occs φ).length) :
    occVar φ (nextOcc φ o) = occVar φ o :=
  ((mem_varPositions φ).1 (nextOcc_mem φ ho)).2

/-- **The next-occurrence map is injective.** For a CNF formula $\varphi$ with $L$ literal
occurrences and positions $o, o' < L$, if the next occurrences of the same variable after $o$ and
after $o'$ are equal, then $o = o'$.

Source: derived here. -/
theorem nextOcc_inj {o o' : ℕ} (ho : o < (occs φ).length) (ho' : o' < (occs φ).length)
    (h : nextOcc φ o = nextOcc φ o') : o = o' := by
  have hx : occVar φ o' = occVar φ o := by
    rw [← occVar_nextOcc φ ho', ← h, occVar_nextOcc φ ho]
  have hm' : o' ∈ varPositions φ (occVar φ o) := hx ▸ mem_varPositions_self φ ho'
  rw [nextOcc_eq_cyc, nextOcc_eq_cyc, hx] at h
  exact cyc_inj (nodup_varPositions φ _) (mem_varPositions_self φ ho) hm' h

/-- **Values constant along the cycles are constant on each variable.**

Source: derived here. -/
theorem eq_of_occVar_eq {value : ℕ → Bool}
    (hvalue : ∀ o < (occs φ).length, value (nextOcc φ o) = value o)
    {o o' : ℕ} (ho : o < (occs φ).length) (ho' : o' < (occs φ).length)
    (h : occVar φ o = occVar φ o') : value o = value o' := by
  have hnd := nodup_varPositions φ (occVar φ o)
  have hm : o ∈ varPositions φ (occVar φ o) := mem_varPositions_self φ ho
  have hm' : o' ∈ varPositions φ (occVar φ o) := h ▸ mem_varPositions_self φ ho'
  have key : ∀ t (ht : t < (varPositions φ (occVar φ o)).length),
      value (varPositions φ (occVar φ o))[t] = value (varPositions φ (occVar φ o))[0] := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have hmt : (varPositions φ (occVar φ o))[t] ∈ varPositions φ (occVar φ o) :=
        List.getElem_mem _
      have hlt := ((mem_varPositions φ).1 hmt).1
      have hx := ((mem_varPositions φ).1 hmt).2
      rw [← ih (by omega), ← cyc_getElem hnd ht, ← hvalue _ hlt, nextOcc_eq_cyc, hx]
  have k1 := key _ (List.idxOf_lt_length_of_mem hm)
  have k2 := key _ (List.idxOf_lt_length_of_mem hm')
  rw [List.getElem_idxOf] at k1 k2
  rw [k1, k2]

end Cycle

/-! ### The abstract construction of a formula -/

section Abstract

variable (φ : CNF)

/-- The successor map on occurrence positions, as a map on `Fin`. -/
private def nextFin (o : Fin (occs φ).length) : Fin (occs φ).length :=
  ⟨nextOcc φ o, nextOcc_lt φ o.2⟩

/-- The clause of an occurrence, as a map into `Fin`. -/
private def clauseFin (o : Fin (occs φ).length) : Fin φ.length :=
  ⟨occClause φ o, occClause_lt φ o.2⟩

/-- The polarity of an occurrence, on `Fin`. -/
private def polFin (o : Fin (occs φ).length) : Bool := occPol φ o

private theorem nextFin_injective : Function.Injective (nextFin φ) := fun o o' h =>
  Fin.ext (nextOcc_inj φ o.2 o'.2 (congrArg Fin.val h))

private theorem nextFin_surjective : Function.Surjective (nextFin φ) :=
  Finite.injective_iff_surjective.1 (nextFin_injective φ)

/-- The code of a point of the abstract construction in `{0, …, 6L - 1}`. -/
private def pointCode : Point (Fin (occs φ).length) (Fin φ.length)
    (Fin ((occs φ).length - φ.length)) → ℕ
  | .shared o => o
  | .own o => 2 * (occs φ).length + o
  | .token o b => 4 * (occs φ).length + 2 * o + b.toNat
  | .clauseX c => (occs φ).length + c
  | .clauseY c => 3 * (occs φ).length + c
  | .wasteX w => (occs φ).length + φ.length + w
  | .wasteY w => 3 * (occs φ).length + φ.length + w

private theorem pointCode_lt (hm : φ.length ≤ (occs φ).length) (p) :
    pointCode φ p < 6 * (occs φ).length := by
  cases p with
  | token o b => have := Bool.toNat_le b; simp only [pointCode]; omega
  | shared o => simp only [pointCode]; omega
  | own o => simp only [pointCode]; omega
  | clauseX c => simp only [pointCode]; omega
  | clauseY c => simp only [pointCode]; omega
  | wasteX w => simp only [pointCode]; omega
  | wasteY w => simp only [pointCode]; omega

private theorem pointCode_injective (hm : φ.length ≤ (occs φ).length) :
    Function.Injective (pointCode φ) := by
  intro p q h
  cases p <;> cases q <;>
    simp only [pointCode, Point.shared.injEq, Point.own.injEq, Point.token.injEq,
      Point.clauseX.injEq, Point.clauseY.injEq, Point.wasteX.injEq, Point.wasteY.injEq,
      reduceCtorEq, Fin.ext_iff] at h ⊢
  all_goals first
    | omega
    | (rename_i b o' b'
       cases b <;> cases b' <;> simp only [Bool.toNat_false, Bool.toNat_true] at h ⊢ <;>
         simp <;> omega)

private theorem exists_pointCode (hm : φ.length ≤ (occs φ).length) {x : ℕ}
    (hx : x < 6 * (occs φ).length) : ∃ p, pointCode φ p = x := by
  by_cases h1 : x < (occs φ).length
  · exact ⟨.shared ⟨x, h1⟩, rfl⟩
  by_cases h2 : x < (occs φ).length + φ.length
  · exact ⟨.clauseX ⟨x - (occs φ).length, by omega⟩, by simp only [pointCode]; omega⟩
  by_cases h3 : x < 2 * (occs φ).length
  · exact ⟨.wasteX ⟨x - (occs φ).length - φ.length, by omega⟩, by simp only [pointCode]; omega⟩
  by_cases h4 : x < 3 * (occs φ).length
  · exact ⟨.own ⟨x - 2 * (occs φ).length, by omega⟩, by simp only [pointCode]; omega⟩
  by_cases h5 : x < 3 * (occs φ).length + φ.length
  · exact ⟨.clauseY ⟨x - 3 * (occs φ).length, by omega⟩, by simp only [pointCode]; omega⟩
  by_cases h6 : x < 4 * (occs φ).length
  · exact ⟨.wasteY ⟨x - 3 * (occs φ).length - φ.length, by omega⟩,
      by simp only [pointCode]; omega⟩
  refine ⟨.token ⟨(x - 4 * (occs φ).length) / 2, by omega⟩
    ((x - 4 * (occs φ).length) % 2 == 1), ?_⟩
  simp only [pointCode]
  rcases Nat.mod_two_eq_zero_or_one (x - 4 * (occs φ).length) with h | h <;> simp [h] <;> omega

/-- The code of a row: the codes of its points. -/
private def rowCode (r : Row (Fin (occs φ).length) (Fin ((occs φ).length - φ.length))) : List ℕ :=
  (rowPoints (nextFin φ) (clauseFin φ) (polFin φ) r).map (pointCode φ)

private theorem rowCode_var (o : Fin (occs φ).length) (b : Bool) :
    rowCode φ (.var o b) = varTriple φ o b := by
  cases b <;> simp [rowCode, rowPoints, pointCode, varTriple, nextFin]

private theorem rowCode_clause (o : Fin (occs φ).length) :
    rowCode φ (.clause o) = clauseTriple φ o := by
  simp [rowCode, rowPoints, pointCode, clauseTriple, clauseFin, polFin]

private theorem rowCode_waste (w : Fin ((occs φ).length - φ.length)) (o : Fin (occs φ).length)
    (b : Bool) : rowCode φ (.waste w o b) = wasteTriple φ w o b := by
  simp [rowCode, rowPoints, pointCode, wasteTriple]

private theorem mem_x3cTriples {s : List ℕ} : s ∈ x3cTriples φ ↔ ∃ r, rowCode φ r = s := by
  constructor
  · intro hs
    simp only [x3cTriples, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hs
    rcases hs with ⟨o, ho, hs | hs | hs⟩ | ⟨w, hw, o, ho, hs | hs⟩
    · exact ⟨.var ⟨o, ho⟩ false, by rw [rowCode_var, hs]⟩
    · exact ⟨.var ⟨o, ho⟩ true, by rw [rowCode_var, hs]⟩
    · exact ⟨.clause ⟨o, ho⟩, by rw [rowCode_clause, hs]⟩
    · exact ⟨.waste ⟨w, hw⟩ ⟨o, ho⟩ false, by rw [rowCode_waste, hs]⟩
    · exact ⟨.waste ⟨w, hw⟩ ⟨o, ho⟩ true, by rw [rowCode_waste, hs]⟩
  · rintro ⟨r, rfl⟩
    cases r with
    | var o b =>
      rw [rowCode_var]
      refine List.mem_append_left _ (List.mem_flatMap.2 ⟨o, List.mem_range.2 o.2, ?_⟩)
      cases b <;> simp
    | clause o =>
      rw [rowCode_clause]
      exact List.mem_append_left _ (List.mem_flatMap.2 ⟨o, List.mem_range.2 o.2, by simp⟩)
    | waste w o b =>
      rw [rowCode_waste]
      refine List.mem_append_right _ (List.mem_flatMap.2 ⟨w, List.mem_range.2 w.2,
        List.mem_flatMap.2 ⟨o, List.mem_range.2 o.2, ?_⟩⟩)
      cases b <;> simp

private theorem rowCode_injective (hm : φ.length ≤ (occs φ).length) :
    Function.Injective (rowCode φ) := fun _ _ h =>
  rowPoints_injective (List.map_injective_iff.2 (pointCode_injective φ hm) h)

private theorem mem_rowCode (hm : φ.length ≤ (occs φ).length) {p} {r} :
    pointCode φ p ∈ rowCode φ r ↔ p ∈ rowPoints (nextFin φ) (clauseFin φ) (polFin φ) r := by
  simp only [rowCode, List.mem_map]
  constructor
  · rintro ⟨p', hp', he⟩
    rwa [pointCode_injective φ hm he] at hp'
  · intro hp
    exact ⟨p, hp, rfl⟩

/-- **Feasibility is an exact cover of the abstract construction.** -/
private theorem feasible_x3cOfCNF_iff_covers (hm : φ.length ≤ (occs φ).length) :
    ExactCoverBy3SetsFeasible (x3cOfCNF φ) ↔
      ∃ sel : Row (Fin (occs φ).length) (Fin ((occs φ).length - φ.length)) → Prop,
        Covers (nextFin φ) (clauseFin φ) (polFin φ) sel := by
  have h6 : 3 * (x3cOfCNF φ).1 = 6 * (occs φ).length := by simp only [x3cOfCNF]; omega
  constructor
  · rintro ⟨sub, hsub, hcov⟩
    refine ⟨fun r => rowCode φ r ∈ sub, fun p => ?_⟩
    obtain ⟨s, ⟨hs, hps⟩, hu⟩ := hcov (pointCode φ p) (by rw [h6]; exact pointCode_lt φ hm p)
    obtain ⟨r, rfl⟩ := (mem_x3cTriples φ).1 (hsub.subset hs)
    exact ⟨r, ⟨hs, (mem_rowCode φ hm).1 hps⟩, fun r' hr' =>
      rowCode_injective φ hm (hu _ ⟨hr'.1, (mem_rowCode φ hm).2 hr'.2⟩)⟩
  · rintro ⟨sel, hsel⟩
    classical
    refine ⟨(x3cTriples φ).filter fun s => decide (∃ r, sel r ∧ rowCode φ r = s),
      List.filter_sublist, fun x hx => ?_⟩
    obtain ⟨p, rfl⟩ := exists_pointCode φ hm (h6 ▸ hx)
    obtain ⟨r, ⟨hr, hp⟩, hu⟩ := hsel p
    refine ⟨rowCode φ r, ⟨?_, (mem_rowCode φ hm).2 hp⟩, ?_⟩
    · exact List.mem_filter.2 ⟨(mem_x3cTriples φ).2 ⟨r, rfl⟩, decide_eq_true ⟨r, hr, rfl⟩⟩
    · rintro s ⟨hs, hxs⟩
      obtain ⟨-, hd⟩ := List.mem_filter.1 hs
      obtain ⟨r', hr', rfl⟩ := of_decide_eq_true hd
      rw [hu r' ⟨hr', (mem_rowCode φ hm).1 hxs⟩]

end Abstract

/-! ### Correctness of the construction -/

section Construction

variable (φ : CNF)

/-- **A formula with nonempty clauses has at least as many occurrences as clauses.**

Source: derived here. -/
theorem length_le_length_occs (hne : ∀ C ∈ φ, C ≠ []) : φ.length ≤ (occs φ).length := by
  have h : ∀ j : Fin φ.length, ∃ o : Fin (occs φ).length, occClause φ o = j := by
    intro j
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (hne _ (List.getElem_mem j.2))
    obtain ⟨o, ho, hc, -, -⟩ := exists_occ_of_mem φ j.2 hl
    exact ⟨⟨o, ho⟩, hc⟩
  choose f hf using h
  have hinj : Function.Injective f := fun j j' hjj => Fin.ext (by rw [← hf j, ← hf j', hjj])
  simpa using Fintype.card_le_of_injective f hinj

/-- **Correctness of the construction.** For a CNF formula all of whose clauses are nonempty,
the construction has an exact cover if and only if the formula is satisfiable.

Source: derived here. -/
theorem feasible_x3cOfCNF_iff (hne : ∀ C ∈ φ, C ≠ []) :
    ExactCoverBy3SetsFeasible (x3cOfCNF φ) ↔ CNFSat φ := by
  have hm := length_le_length_occs φ hne
  rw [feasible_x3cOfCNF_iff_covers φ hm]
  constructor
  · rintro ⟨sel, hsel⟩
    obtain ⟨value, hcyc, hcl⟩ := values_of_covers (nextFin_injective φ) hsel
    classical
    let val : ℕ → Bool := fun i => if h : i < (occs φ).length then value ⟨i, h⟩ else false
    have hval : ∀ o < (occs φ).length, val (nextOcc φ o) = val o := by
      intro o ho
      simp only [val, dite_eq_left ho, dite_eq_left (nextOcc_lt φ ho)]
      exact hcyc ⟨o, ho⟩
    refine ⟨fun x => if h : ∃ o, o < (occs φ).length ∧ occVar φ o = x then val h.choose
      else false, fun C hC => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
    obtain ⟨o, hco, hvo⟩ := hcl ⟨j, hj⟩
    have hj' : occClause φ o = j := congrArg Fin.val hco
    refine ⟨occVar φ o, occPol φ o, ?_, ?_⟩
    · have hmem := mem_getElem_occClause φ o.2
      simp only [hj'] at hmem
      exact hmem
    · have hex : ∃ o', o' < (occs φ).length ∧ occVar φ o' = occVar φ o := ⟨o, o.2, rfl⟩
      dsimp only
      rw [dite_eq_left hex]
      obtain ⟨hlt, hvar⟩ := hex.choose_spec
      rw [eq_of_occVar_eq φ hval hlt o.2 hvar]
      simp only [val, dite_eq_left o.2]
      exact hvo
  · rintro ⟨v, hv⟩
    classical
    have hpick : ∀ j : Fin φ.length, ∃ o : Fin (occs φ).length,
        occClause φ o = j ∧ v (occVar φ o) = occPol φ o := by
      intro j
      obtain ⟨x, b, hxb, hvx⟩ := hv _ (List.getElem_mem j.2)
      obtain ⟨o, ho, hc, hx, hb⟩ := exists_occ_of_mem φ j.2 hxb
      exact ⟨⟨o, ho⟩, hc, by rw [hx, hb]; exact hvx⟩
    choose pick hpc hpt using hpick
    have hpick' : ∀ j, clauseFin φ (pick j) = j := fun j => Fin.ext (hpc j)
    have hpinj : Function.Injective pick := fun j j' h => by
      rw [← hpick' j, ← hpick' j', h]
    have hcard : Fintype.card {o : Fin (occs φ).length // o ∉ Set.range pick} =
        (occs φ).length - φ.length := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin]
      congr 1
      exact (Fintype.card_congr (Equiv.refl _)).trans
        (by rw [Set.card_range_of_injective hpinj, Fintype.card_fin])
    let e := (Fintype.equivFinOfCardEq hcard).symm
    have hwinj : Function.Injective fun w => (e w).1 := fun w w' h =>
      e.injective (Subtype.ext h)
    have hwaste : ∀ o, (∃ w, (e w).1 = o) ↔ ¬∃ c, pick c = o := by
      intro o
      constructor
      · rintro ⟨w, rfl⟩
        exact (e w).2
      · intro h
        exact ⟨e.symm ⟨o, h⟩, by simp⟩
    exact ⟨_, covers_selection (nextFin_injective φ) (nextFin_surjective φ)
      (value := fun o => v (occVar φ o)) (fun o => by simp [nextFin, occVar_nextOcc φ o.2])
      hpick' (fun j => hpt j) hwinj hwaste⟩

/-- **The construction is well formed.**

Source: derived here. -/
theorem wellFormed_x3cOfCNF (hm : φ.length ≤ (occs φ).length) : WellFormed (x3cOfCNF φ) := by
  intro s hs
  obtain ⟨r, rfl⟩ := (mem_x3cTriples φ).1 hs
  refine ⟨by cases r <;> simp [rowCode, rowPoints],
    List.Nodup.map (pointCode_injective φ hm) (rowPoints_nodup r), ?_⟩
  intro x hx
  obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
  have := pointCode_lt φ hm p
  simp only [x3cOfCNF]
  omega

/-- **Every element of the construction's universe lies in some triple.**

Source: derived here. -/
theorem exists_mem_x3cOfCNF (hne : ∀ C ∈ φ, C ≠ []) {x : ℕ} (hx : x < 3 * (x3cOfCNF φ).1) :
    ∃ s ∈ (x3cOfCNF φ).2, x ∈ s := by
  have hm := length_le_length_occs φ hne
  obtain ⟨p, rfl⟩ := exists_pointCode φ hm (x := x) (by simp only [x3cOfCNF] at hx; omega)
  have hcl : ∀ c : Fin φ.length, ∃ o, clauseFin φ o = c := by
    intro c
    obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ (hne _ (List.getElem_mem c.2))
    obtain ⟨o, ho, hc, -, -⟩ := exists_occ_of_mem φ c.2 hl
    exact ⟨⟨o, ho⟩, Fin.ext hc⟩
  have hrow : ∃ r, p ∈ rowPoints (nextFin φ) (clauseFin φ) (polFin φ) r := by
    cases p with
    | shared o => exact ⟨.var o false, by simp [rowPoints]⟩
    | own o => exact ⟨.var o false, by simp [rowPoints]⟩
    | token o b => exact ⟨.var o (!b), by simp [rowPoints]⟩
    | clauseX c =>
      obtain ⟨o, ho⟩ := hcl c
      exact ⟨.clause o, by simp [rowPoints, ho]⟩
    | clauseY c =>
      obtain ⟨o, ho⟩ := hcl c
      exact ⟨.clause o, by simp [rowPoints, ho]⟩
    | wasteX w => exact ⟨.waste w ⟨0, by have := w.2; omega⟩ false, by simp [rowPoints]⟩
    | wasteY w => exact ⟨.waste w ⟨0, by have := w.2; omega⟩ false, by simp [rowPoints]⟩
  obtain ⟨r, hr⟩ := hrow
  exact ⟨rowCode φ r, (mem_x3cTriples φ).2 ⟨r, rfl⟩, (mem_rowCode φ hm).2 hr⟩

/-- **Number of triples of the construction.** For a formula with $m$ clauses and $L$ literal
occurrences, the construction has $3L + 2L(L - m)$ triples.

Source: derived here. -/
theorem length_x3cTriples :
    (x3cTriples φ).length =
      3 * (occs φ).length + 2 * (occs φ).length * ((occs φ).length - φ.length) := by
  simp [x3cTriples, List.length_flatMap]
  ring

end Construction

/-! ### The fixed instances -/

/-- **The fixed yes-instance is well formed.** Its single triple lists three distinct numbers below
$3$.

Source: derived here. -/
theorem wellFormed_yesX3C : WellFormed yesX3C := by
  unfold WellFormed yesX3C
  decide

/-- **The fixed yes-instance has an exact cover.** Its single triple covers $\{0, 1, 2\}$.

Source: derived here. -/
theorem feasible_yesX3C : ExactCoverBy3SetsFeasible yesX3C := by
  refine ⟨[[0, 1, 2]], List.Sublist.refl _, fun x hx => ⟨[0, 1, 2], ⟨by simp, ?_⟩, ?_⟩⟩
  · simp only [yesX3C] at hx
    simp
    omega
  · rintro s ⟨hs, -⟩
    simpa using hs

/-- **The fixed no-instance is well formed.** Each of its triples lists three distinct numbers
below $6$.

Source: derived here. -/
theorem wellFormed_noX3C : WellFormed noX3C := by
  unfold WellFormed noX3C
  decide

/-- **The fixed no-instance has no exact cover.** Covering $2$ needs $\{0, 1, 2\}$ and covering $4$
needs $\{0, 3, 4\}$, which both contain $0$.

Source: derived here. -/
theorem not_feasible_noX3C : ¬ExactCoverBy3SetsFeasible noX3C := by
  rintro ⟨sub, hsub, h⟩
  have hmem : ∀ s ∈ sub, s = [0, 1, 2] ∨ s = [0, 3, 4] ∨ s = [1, 3, 5] := fun s hs => by
    simpa [noX3C] using hsub.subset hs
  obtain ⟨a, ⟨ha, h2⟩, -⟩ := h 2 (by simp [noX3C])
  obtain ⟨b, ⟨hb, h4⟩, -⟩ := h 4 (by simp [noX3C])
  obtain ⟨c, -, hc⟩ := h 0 (by simp [noX3C])
  have ea : a = [0, 1, 2] := by rcases hmem a ha with rfl | rfl | rfl <;> simp_all
  have eb : b = [0, 3, 4] := by rcases hmem b hb with rfl | rfl | rfl <;> simp_all
  subst ea eb
  have e1 := hc _ ⟨ha, by simp⟩
  have e2 := hc _ ⟨hb, by simp⟩
  exact absurd (e1.trans e2.symm) (by decide)

/-- **Every element of the fixed yes-instance lies in a triple.** For every natural number below
three times its $q$, some triple of the fixed yes-instance contains it.

Source: derived here. -/
theorem exists_mem_yesX3C {x : ℕ} (hx : x < 3 * yesX3C.1) : ∃ s ∈ yesX3C.2, x ∈ s := by
  simp only [yesX3C] at hx ⊢
  exact ⟨[0, 1, 2], by simp, by simp; omega⟩

/-- **Every element of the fixed no-instance lies in a triple.** For every natural number below
three times its $q$, some triple of the fixed no-instance contains it.

Source: derived here. -/
theorem exists_mem_noX3C {x : ℕ} (hx : x < 3 * noX3C.1) : ∃ s ∈ noX3C.2, x ∈ s := by
  simp only [noX3C] at hx ⊢
  rcases (by omega : x < 3 ∨ x = 3 ∨ x = 4 ∨ x = 5) with h | rfl | rfl | rfl
  · exact ⟨[0, 1, 2], by simp, by simp; omega⟩
  · exact ⟨[0, 3, 4], by simp, by simp⟩
  · exact ⟨[0, 3, 4], by simp, by simp⟩
  · exact ⟨[1, 3, 5], by simp, by simp⟩

/-! ### The reduction on bit strings -/

/-- **The clause test.** For a CNF formula $\varphi$, the clause test holds exactly when every
clause of $\varphi$ is nonempty and has at most three literals.

Source: derived here. -/
theorem clausesOk_eq_true {φ : CNF} : clausesOk φ = true ↔ ∀ C ∈ φ, C ≠ [] ∧ C.length ≤ 3 := by
  simp [clausesOk, List.all_eq_true]

/-- **The reduction on undecodable input.** For a bit string $x$ that does not decode to a CNF
formula, the reduction on instances gives the fixed no-instance.

Source: derived here. -/
theorem reduceX3CData_of_decodeCNF_eq_none {x : List Bool} (h : decodeCNF x = none) :
    reduceX3CData x = noX3C := by
  simp [reduceX3CData, h]

/-- **The reduction on the code of a formula.**

Source: derived here. -/
theorem reduceX3CData_encodeCNF (φ : CNF) :
    reduceX3CData (encodeCNF φ) =
      if φ.isEmpty then yesX3C else if clausesOk φ then x3cOfCNF φ else noX3C := by
  simp [reduceX3CData]

/-- **Correctness of the reduction.** For every bit string $x$, the reduction's output is a
yes-instance of EXACT COVER BY 3-SETS exactly when $x$ is a yes-instance of 3SAT.

Source: derived here. -/
theorem exactCoverBy3SetsDec_reduceX3C (x : List Bool) :
    exactCoverBy3SetsDec (reduceX3C x) = sat3Dec x := by
  rw [Bool.eq_iff_iff]
  simp only [exactCoverBy3SetsDec, reduceX3C, MetaMathlibExt.BitstringEncoding.bitDecode_bitEncode,
    sat3Dec, decide_eq_true_eq]
  unfold reduceX3CData
  cases hx : decodeCNF x with
  | none =>
    simp only
    constructor
    · rintro ⟨-, hf⟩
      exact absurd hf not_feasible_noX3C
    · rintro ⟨φ, rfl, -⟩
      simp at hx
  | some φ =>
    obtain rfl : x = encodeCNF φ := (decodeCNF_eq_some_iff _ _).1 hx
    have key : (∃ ψ : CNF, encodeCNF ψ = encodeCNF φ ∧ is3 ψ = true ∧ CNFSat ψ) ↔
        is3 φ = true ∧ CNFSat φ :=
      ⟨fun ⟨ψ, h, h3, hs⟩ => encodeCNF_injective h ▸ ⟨h3, hs⟩, fun h => ⟨φ, rfl, h⟩⟩
    rw [key]
    simp only
    split_ifs with h0 hok
    · obtain rfl : φ = [] := List.isEmpty_iff.1 h0
      simp [wellFormed_yesX3C, feasible_yesX3C, is3, CNFSat]
    · have hall := clausesOk_eq_true.1 hok
      have hne : ∀ C ∈ φ, C ≠ [] := fun C hC => (hall C hC).1
      have h3 : is3 φ = true := List.all_eq_true.2 fun C hC => by simpa using (hall C hC).2
      rw [feasible_x3cOfCNF_iff φ hne]
      simp [wellFormed_x3cOfCNF φ (length_le_length_occs φ hne), h3]
    · simp only [wellFormed_noX3C, not_feasible_noX3C, and_false, false_iff, not_and]
      rintro h3 ⟨v, hv⟩
      apply hok
      refine clausesOk_eq_true.2 fun C hC => ⟨?_, ?_⟩
      · obtain ⟨y, b, hyb, -⟩ := hv C hC
        exact List.ne_nil_of_mem hyb
      · simpa using List.all_eq_true.1 h3 C hC

/-- **Every output of the reduction is well formed.**

Source: derived here. -/
theorem wellFormed_reduceX3CData (x : List Bool) : WellFormed (reduceX3CData x) := by
  unfold reduceX3CData
  split
  · exact wellFormed_noX3C
  · rename_i φ _
    split_ifs with h0 hok
    · exact wellFormed_yesX3C
    · exact wellFormed_x3cOfCNF φ
        (length_le_length_occs φ fun C hC => (clausesOk_eq_true.1 hok C hC).1)
    · exact wellFormed_noX3C

/-- **Every output of the reduction has a nonempty universe, each of whose elements lies in some
triple.**

Source: derived here. -/
theorem exists_mem_reduceX3CData (x : List Bool) :
    1 ≤ (reduceX3CData x).1 ∧
      ∀ e < 3 * (reduceX3CData x).1, ∃ s ∈ (reduceX3CData x).2, e ∈ s := by
  unfold reduceX3CData
  split
  · exact ⟨by simp [noX3C], fun e he => exists_mem_noX3C he⟩
  · rename_i φ _
    split_ifs with h0 hok
    · exact ⟨by simp [yesX3C], fun e he => exists_mem_yesX3C he⟩
    · have hne : ∀ C ∈ φ, C ≠ [] := fun C hC => (clausesOk_eq_true.1 hok C hC).1
      refine ⟨?_, fun e he => exists_mem_x3cOfCNF φ hne he⟩
      have hm := length_le_length_occs φ hne
      have hpos : 0 < φ.length := List.length_pos_iff.2 (by simpa using h0)
      simp only [x3cOfCNF]
      omega
    · exact ⟨by simp [noX3C], fun e he => exists_mem_noX3C he⟩

private theorem two_mul_length_le_flatMap_encodeLit (C : CNFClause) :
    2 * C.length ≤ (C.flatMap encodeLit).length := by
  induction C with
  | nil => simp
  | cons l C ih =>
    simp only [List.flatMap_cons, List.length_append, encodeLit_length, List.length_cons]
    omega

private theorem length_le_flatMap_encodeClause (φ : CNF) :
    3 * (φ.map List.length).sum + φ.length ≤ (φ.flatMap encodeClause).length := by
  induction φ with
  | nil => simp
  | cons C φ ih =>
    have := two_mul_length_le_flatMap_encodeLit C
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons,
      List.length_cons, encodeClause, List.length_replicate]
    omega

/-- **Occurrences and clauses against the code length.** For a CNF formula with $m$ clauses and
$L$ literal occurrences, its binary code has at least $3L + 2m + 1$ bits.

Source: derived here. -/
theorem length_occs_le_length_encodeCNF (φ : CNF) :
    3 * (occs φ).length + 2 * φ.length + 1 ≤ (encodeCNF φ).length := by
  rw [length_occs]
  have := length_le_flatMap_encodeClause φ
  simp only [encodeCNF, List.length_append, List.length_replicate, List.length_cons]
  omega

/-- **Size of the reduction's output.** For every bit string $x$, the reduction's output has
$q \le |x| + 2$ and at most $|x|^2 + |x| + 3$ triples.

Source: derived here. -/
theorem size_reduceX3CData (x : List Bool) :
    (reduceX3CData x).1 ≤ x.length + 2 ∧
      (reduceX3CData x).2.length ≤ x.length ^ 2 + x.length + 3 := by
  unfold reduceX3CData
  split
  · simp [noX3C]
  · rename_i φ hx
    obtain rfl := (decodeCNF_eq_some_iff _ _).1 hx
    split_ifs
    · simp [yesX3C]
    · have h := length_occs_le_length_encodeCNF φ
      simp only [x3cOfCNF, length_x3cTriples]
      constructor
      · omega
      · have h1 : (occs φ).length - φ.length ≤ (occs φ).length := Nat.sub_le _ _
        have h2 : 2 * (occs φ).length * ((occs φ).length - φ.length) ≤
            2 * (occs φ).length * (occs φ).length := Nat.mul_le_mul_left _ h1
        have h3 : 3 * (occs φ).length ≤ (encodeCNF φ).length := by omega
        have h4 : 9 * ((occs φ).length * (occs φ).length) ≤
            (encodeCNF φ).length * (encodeCNF φ).length := by
          have := Nat.mul_le_mul h3 h3
          nlinarith
        nlinarith
    · simp [noX3C]

/-- **Elements of the reduction's output.** For every bit string $x$, every element of every
triple of the reduction's output is less than $3(|x| + 2)$.

Source: derived here. -/
theorem lt_of_mem_reduceX3CData (x : List Bool) {s : List ℕ} (hs : s ∈ (reduceX3CData x).2)
    {e : ℕ} (he : e ∈ s) : e < 3 * (x.length + 2) := by
  have h1 := ((wellFormed_reduceX3CData x) s hs).2.2 e he
  have h2 := (size_reduceX3CData x).1
  omega


/-! ### Length of the encoded output -/

section Length

open MetaMathlibExt.BitstringEncoding

private theorem size_le_self (n : ℕ) : n.size ≤ n := Nat.size_le.2 Nat.lt_two_pow_self

private theorem length_bitEncode_list {α : Type} [MetaMathlibExt.BitstringEncoding α]
    (l : List α) : (bitEncode l).length = (l.map fun a => 2 * (bitEncode a).length + 1).sum := by
  change (((l.map bitEncode).map delimit).flatten).length = _
  rw [List.length_flatten, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => by simp [length_delimit]

private theorem length_bitEncode_prod {α β : Type} [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (p : α × β) :
    (bitEncode p).length = 2 * (bitEncode p.1).length + 1 + (bitEncode p.2).length := by
  change (delimit (bitEncode p.1) ++ bitEncode p.2).length = _
  simp [length_delimit]

private theorem sum_map_le {β : Type} (l : List β) (f : β → ℕ) (c : ℕ) (h : ∀ a ∈ l, f a ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have h1 := h a (by simp)
    have h2 := ih fun b hb => h b (by simp [hb])
    rw [Nat.succ_mul]
    omega

/-- **Length of the reduction's output.** For every bit string $x$, the canonical bitstring code
of the reduction's output has at most $250 (|x| + 1)^3$ bits.

Source: derived here. -/
theorem length_reduceX3C_le (x : List Bool) :
    (reduceX3C x).length ≤ 250 * (x.length + 1) ^ 3 := by
  obtain ⟨hq, hM⟩ := size_reduceX3CData x
  have hwf := wellFormed_reduceX3CData x
  have htrip : ∀ s ∈ (reduceX3CData x).2,
      2 * (bitEncode s).length + 1 ≤ 36 * x.length + 67 := by
    intro s hs
    obtain ⟨hlen, -, hlt⟩ := hwf s hs
    have hsum := sum_map_le s (fun e => 2 * (bitEncode e).length + 1) (6 * x.length + 11)
      fun e he => by
        have h1 := hlt e he
        have h2 := size_le_self e
        simp only [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
        omega
    rw [length_bitEncode_list, hlen] at *
    omega
  have hC : (bitEncode (reduceX3CData x).2).length ≤
      (x.length ^ 2 + x.length + 3) * (36 * x.length + 67) := by
    rw [length_bitEncode_list]
    exact (sum_map_le _ _ _ htrip).trans (Nat.mul_le_mul_right _ hM)
  have hq' : (bitEncode (reduceX3CData x).1).length ≤ x.length + 2 := by
    rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode]
    exact (size_le_self _).trans hq
  rw [reduceX3C, length_bitEncode_prod]
  nlinarith [hC, hq']

end Length

end Cslib.Complexity.Karp

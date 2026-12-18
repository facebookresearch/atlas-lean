/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ConjunctiveQueries
public import Mathlib.Data.Finset.Card

/-!
# Finite containment tests for conjunctive queries with strict comparisons

With no constants or negated relational atoms, the values in a satisfying assignment may be
replaced by their ranks among the distinct values it uses. A containment test then needs only
frozen instances for the finite rank assignments of the source query.
-/

@[expose] public section

namespace Cslib.Databases.ConjunctiveQueries.WithLt

/-- A constant-free conjunctive query with a list of variable-variable strict comparisons. -/
structure Query where
  /-- The head and the positive relational atoms. -/
  cq : CQ
  /-- Each pair requires the first variable's value to be strictly less than the second's. -/
  lt : List (ℕ × ℕ)

/-- The variables that occur as arguments of positive relational atoms. -/
def Query.bodyVars (q : Query) : Finset ℕ :=
  (q.cq.body.flatMap fun a => a.2).toFinset

/-- Every head variable and comparison operand occurs in a positive relational atom. -/
def Query.Safe (q : Query) : Prop :=
  (∀ x ∈ q.cq.head, x ∈ q.bodyVars) ∧
    ∀ p ∈ q.lt, p.1 ∈ q.bodyVars ∧ p.2 ∈ q.bodyVars

/-- The assignment satisfies every strict comparison in the query. -/
def Query.LtHolds (q : Query) (σ : Assign) : Prop :=
  ∀ p ∈ q.lt, σ p.1 < σ p.2

/-- The assignment satisfies both the relational atoms and the strict comparisons. -/
def Query.Satisfies (q : Query) (D : DB) (σ : Assign) : Prop :=
  Cslib.Databases.ConjunctiveQueries.Satisfies D q.cq σ ∧ q.LtHolds σ

/-- On every natural-number-valued database, each assignment satisfying the source has
a target assignment satisfying the target with the same ordered head tuple. -/
def Contained (p q : Query) : Prop :=
  ∀ (D : DB) (σ : Assign), p.Satisfies D σ →
    ∃ τ : Assign, q.Satisfies D τ ∧ q.cq.head.map τ = p.cq.head.map σ

/-- A function from the relational body variables to `Fin n`. Distinct variables may
share a rank, and not every rank need be used. -/
abbrev RankAssign (q : Query) (n : ℕ) := ↥(q.bodyVars) → Fin n

/-- Send each relational body variable to the natural-number value of its assigned
rank, and every variable outside `q.bodyVars` to zero. -/
def RankAssign.extend {q : Query} {n : ℕ} (ρ : RankAssign q n) : Assign :=
  fun x => if h : x ∈ q.bodyVars then (ρ ⟨x, h⟩).val else 0

/-- The database of exactly the positive body facts obtained by applying the assignment,
grouped by relation name. The head and comparisons add no facts.

This follows the basic canonical database construction in Ullman, *Information
integration using logical views*, §1.3, pp. 193–194. The `canonDB` encoding is our own. -/
def frozenDB (q : Query) (σ : Assign) : DB :=
  canonDB ⟨[], q.cq.body.map (fun a => (a.1, a.2.map σ))⟩

/-- Put `m = p.bodyVars.card`. For each source body assignment to `Fin m` satisfying
the source comparisons, require a target body assignment to the same `Fin m`
satisfying the target on the source's frozen database and giving exactly the
source's ordered head tuple.

Ullman, *Information integration using logical views*, §1.3, pp. 193–194, describes
ordered equality blocks and basic canonical databases. This `Fin m` representation
allowing ties and unused ranks is our own. -/
def RankTests (p q : Query) : Prop :=
  ∀ ρ : RankAssign p p.bodyVars.card, p.LtHolds ρ.extend →
    ∃ τ : RankAssign q p.bodyVars.card,
      q.Satisfies (frozenDB p ρ.extend) τ.extend ∧
        q.cq.head.map τ.extend = p.cq.head.map ρ.extend

private theorem mem_bodyVars {q : Query} {x : ℕ} :
    x ∈ q.bodyVars ↔ ∃ a ∈ q.cq.body, x ∈ a.2 := by
  unfold Query.bodyVars
  rw [List.mem_toFinset]
  exact List.mem_flatMap

private theorem extend_val {q : Query} {n : ℕ} (ρ : RankAssign q n) {x : ℕ}
    (hx : x ∈ q.bodyVars) : ρ.extend x = (ρ ⟨x, hx⟩).val := by
  unfold RankAssign.extend
  rw [dite_eq_left hx]

private theorem map_eq_on (l : List ℕ) (f g : Assign) (h : ∀ x ∈ l, f x = g x) :
    l.map f = l.map g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      have hx := h x (List.mem_cons.mpr (Or.inl rfl))
      have ht := ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))
      change f x :: xs.map f = g x :: xs.map g
      rw [hx, ht]

private theorem mem_frozenDB {q : Query} {σ : Assign} {r : ℕ} {t : List ℕ} :
    t ∈ frozenDB q σ r ↔ ∃ a ∈ q.cq.body, a.1 = r ∧ a.2.map σ = t := by
  unfold frozenDB canonDB
  rw [List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨b, hb, ht⟩
    obtain ⟨hb', hr⟩ := List.mem_filter.mp hb
    obtain ⟨a, ha, he⟩ := List.mem_map.mp hb'
    subst b
    exact ⟨a, ha, of_decide_eq_true hr, ht⟩
  · rintro ⟨a, ha, hr, ht⟩
    refine ⟨(a.1, a.2.map σ), List.mem_filter.mpr ⟨?_, ?_⟩, ht⟩
    · exact List.mem_map.mpr ⟨a, ha, rfl⟩
    · simp [hr]

private theorem facts_hold_in_frozen (q : Query) (σ : Assign) :
    Cslib.Databases.ConjunctiveQueries.Satisfies (frozenDB q σ) q.cq σ := by
  intro a ha
  exact mem_frozenDB.mpr ⟨a, ha, rfl, rfl⟩

private theorem source_value_of_frozen {p q : Query} {σ τ : Assign}
    (h : Cslib.Databases.ConjunctiveQueries.Satisfies (frozenDB p σ) q.cq τ)
    {x : ℕ} (hx : x ∈ q.bodyVars) : ∃ y ∈ p.bodyVars, σ y = τ x := by
  obtain ⟨a, ha, hxa⟩ := mem_bodyVars.mp hx
  obtain ⟨b, hb, _, hvals⟩ := mem_frozenDB.mp (h a ha)
  have hv : τ x ∈ a.2.map τ := List.mem_map.mpr ⟨x, hxa, rfl⟩
  rw [← hvals] at hv
  obtain ⟨y, hy, he⟩ := List.mem_map.mp hv
  exact ⟨y, mem_bodyVars.mpr ⟨b, hb, hy⟩, he⟩

private def rankOf (s : Finset ℕ) (x : ℕ) : ℕ := (s.filter (· < x)).card

private theorem rank_filter_subset {s : Finset ℕ} {x y : ℕ} (hxy : x ≤ y) :
    s.filter (· < x) ⊆ s.filter (· < y) := by
  intro v hv
  obtain ⟨hs, hvx⟩ := Finset.mem_filter.mp hv
  exact Finset.mem_filter.mpr ⟨hs, Nat.lt_of_lt_of_le hvx hxy⟩

private theorem rank_lt_card {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) : rankOf s x < s.card := by
  have hsub : s.filter (· < x) ⊆ s := by
    intro v hv
    exact (Finset.mem_filter.mp hv).1
  have hnot : x ∉ s.filter (· < x) := fun h => Nat.lt_irrefl x (Finset.mem_filter.mp h).2
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨x, hx, hnot⟩)

private theorem rank_lt_of_lt {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hxy : x < y) :
    rankOf s x < rankOf s y := by
  have hsub := rank_filter_subset (s := s) hxy.le
  have hmem : x ∈ s.filter (· < y) := Finset.mem_filter.mpr ⟨hx, hxy⟩
  have hnot : x ∉ s.filter (· < x) := fun h => Nat.lt_irrefl x (Finset.mem_filter.mp h).2
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨x, hmem, hnot⟩)

private theorem lt_of_rank_lt {s : Finset ℕ} {x y : ℕ} (h : rankOf s x < rankOf s y) :
    x < y := by
  by_contra hxy
  have hyx : y ≤ x := Nat.le_of_not_gt hxy
  have hle : rankOf s y ≤ rankOf s x := Finset.card_le_card (rank_filter_subset hyx)
  exact (Nat.not_lt_of_ge hle) h

private theorem eq_of_rank_eq {s : Finset ℕ} {x y : ℕ} (hx : x ∈ s) (hy : y ∈ s)
    (h : rankOf s x = rankOf s y) : x = y := by
  rcases lt_trichotomy x y with hxy | he | hyx
  · exact False.elim (Nat.ne_of_lt (rank_lt_of_lt hx hxy) h)
  · exact he
  · exact False.elim (Nat.ne_of_lt (rank_lt_of_lt hy hyx) h.symm)

private noncomputable def unrank (s : Finset ℕ) (i : ℕ) : ℕ := by
  classical
  exact if h : ∃ x ∈ s, rankOf s x = i then Classical.choose h else 0

private theorem unrank_rank {s : Finset ℕ} {x : ℕ} (hx : x ∈ s) :
    unrank s (rankOf s x) = x := by
  classical
  have h : ∃ y ∈ s, rankOf s y = rankOf s x := ⟨x, hx, rfl⟩
  unfold unrank
  rw [dite_eq_left h]
  exact eq_of_rank_eq (Classical.choose_spec h).1 hx (Classical.choose_spec h).2

/-- For two constant-free queries over `ℕ` with only positive relational atoms and
strict variable-to-variable comparisons, assume every head variable and comparison
operand of each query appears in its positive body. Then containment of the source
in the target holds if and only if all `RankTests` hold, with both assignments valued
in `Fin p.bodyVars.card` and each target answer matching the ordered source head on
the source's frozen positive body.

Compare Jeffrey D. Ullman, *Information integration using logical views*, Theoretical Computer
Science 239 (2000), §1.3, pp. 193–194, and Example 1.5, p. 194,
doi:10.1016/S0304-3975(99)00219-4; the finite-function encoding is our own, and the equivalence
for these bounded tests, allowing unused ranks, is derived here. -/
theorem containedLt_iff_rankTests (p q : Query) (hp : p.Safe) (hq : q.Safe) :
    Contained p q ↔ RankTests p q := by
  constructor
  · intro h ρ hρ
    obtain ⟨τ, ⟨hbody, hlt⟩, hhead⟩ := h (frozenDB p ρ.extend) ρ.extend
      ⟨facts_hold_in_frozen p ρ.extend, hρ⟩
    let tr : RankAssign q p.bodyVars.card := fun x => ⟨τ x, by
      obtain ⟨y, hy, he⟩ := source_value_of_frozen hbody x.property
      rw [← he, extend_val ρ hy]
      exact (ρ ⟨y, hy⟩).isLt⟩
    have htr (x : ℕ) (hx : x ∈ q.bodyVars) : tr.extend x = τ x := extend_val tr hx
    refine ⟨tr, ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      have hmap := map_eq_on a.2 tr.extend τ fun x hx => htr x (mem_bodyVars.mpr ⟨a, ha, hx⟩)
      change a.2.map tr.extend ∈ frozenDB p ρ.extend a.1
      rw [hmap]
      exact hbody a ha
    · intro a ha
      obtain ⟨hx, hy⟩ := hq.2 a ha
      rw [htr _ hx, htr _ hy]
      exact hlt a ha
    · rw [map_eq_on q.cq.head tr.extend τ (fun x hx => htr x (hq.1 x hx))]
      exact hhead
  · intro h D σ hσ
    obtain ⟨hpBody, hpLt⟩ := hσ
    let s := p.bodyVars.image σ
    have hs (x : ℕ) (hx : x ∈ p.bodyVars) : σ x ∈ s := Finset.mem_image.mpr ⟨x, hx, rfl⟩
    have hcard : s.card ≤ p.bodyVars.card := Finset.card_image_le
    let ρ : RankAssign p p.bodyVars.card := fun x =>
      ⟨rankOf s (σ x), (rank_lt_card (hs x x.property)).trans_le hcard⟩
    have hρ {x : ℕ} (hx : x ∈ p.bodyVars) : ρ.extend x = rankOf s (σ x) := extend_val ρ hx
    have hrLt : p.LtHolds ρ.extend := by
      intro a ha
      obtain ⟨hx, hy⟩ := hp.2 a ha
      rw [hρ hx, hρ hy]
      exact rank_lt_of_lt (hs _ hx) (hpLt a ha)
    obtain ⟨τ, ⟨hqBody, hqLt⟩, hhead⟩ := h ρ hrLt
    have hread (x : ℕ) (hx : x ∈ p.bodyVars) : unrank s (ρ.extend x) = σ x := by
      rw [hρ hx]
      exact unrank_rank (hs x hx)
    have hdecode (l : List ℕ) (hl : ∀ x ∈ l, x ∈ p.bodyVars) :
        (l.map ρ.extend).map (unrank s) = l.map σ := by
      rw [List.map_map]
      exact map_eq_on l (unrank s ∘ ρ.extend) σ fun x hx => hread x (hl x hx)
    refine ⟨unrank s ∘ τ.extend, ⟨?_, ?_⟩, ?_⟩
    · intro a ha
      obtain ⟨b, hb, hr, ht⟩ := mem_frozenDB.mp (hqBody a ha)
      have hmem : ∀ x ∈ b.2, x ∈ p.bodyVars := fun x hx => mem_bodyVars.mpr ⟨b, hb, hx⟩
      change a.2.map (unrank s ∘ τ.extend) ∈ D a.1
      rw [← List.map_map, ← ht, hdecode b.2 hmem, ← hr]
      exact hpBody b hb
    · intro a ha
      obtain ⟨hx, hy⟩ := hq.2 a ha
      obtain ⟨x, hxIn, hxEq⟩ := source_value_of_frozen hqBody hx
      obtain ⟨y, hyIn, hyEq⟩ := source_value_of_frozen hqBody hy
      change unrank s (τ.extend a.1) < unrank s (τ.extend a.2)
      rw [← hxEq, ← hyEq, hread _ hxIn, hread _ hyIn]
      apply lt_of_rank_lt (s := s)
      rw [← hρ hxIn, ← hρ hyIn, hxEq, hyEq]
      exact hqLt a ha
    · rw [← List.map_map, hhead, hdecode p.cq.head hp.1]

end Cslib.Databases.ConjunctiveQueries.WithLt

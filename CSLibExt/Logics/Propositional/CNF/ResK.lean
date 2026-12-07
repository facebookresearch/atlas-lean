/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.CNF.Resolution
public import Mathlib.Data.Finset.Image

/-!
# k-DNF resolution

Res(k) extends clausal resolution by allowing conjunctions of at most `k` literals as
terms in each disjunctive line. It originates in Krajíček's bounded-conjunction proof
systems. The rules of `Step` and the line count of `Refutation.size` here follow
Sofronova and Sokolov, Section 2.

We represent terms and lines as finite sets, so exchange and contraction do not require
proof steps. The width bound is on terms, not the number of disjuncts. Proof size counts
lines, including repeated lines and the final empty line. Weakening adds a singleton
literal disjunct, not an arbitrary term of width at most `k`. Starting with the single
earlier line `p`, it does not add `q ∧ r` in one step; AND-introduction for that term uses
the earlier lines `p ∨ q` and `p ∨ r`. Equivalence of refutability does not identify size
measures between presentations.

## References

* J. Krajíček, *On the weak pigeonhole principle*, Fundamenta Mathematicae 170 (2001),
  123–140, Definition 1.1, <https://doi.org/10.4064/fm170-1-8>.
* A. Sofronova and D. Sokolov, *A Lower Bound for k-DNF Resolution on Random CNF Formulas
  via Expansion*, CCC 2025, Section 2, <https://doi.org/10.4230/LIPIcs.CCC.2025.32>.
-/

@[expose] public section

namespace Cslib.Logic.LegacyPL.ResK

/-- A conjunction of existing CNF literals. -/
abbrev Term := Finset (Nat × Bool)

/-- A disjunction of terms. The empty finset denotes false, not the empty conjunction. -/
abbrev DNF := Finset Term

/-- A term is true if every literal in the term is satisfied. -/
def Term.Satisfies (a : Nat → Bool) (t : Term) : Prop :=
  ∀ l ∈ t, CNFLiteral.Satisfies a l

/-- A line is true if some term in the line is satisfied. -/
def DNF.Satisfies (a : Nat → Bool) (F : DNF) : Prop :=
  ∃ t ∈ F, Term.Satisfies a t

/-- Each term of the line contains at most `k` literals. -/
def DNF.WidthLE (k : Nat) (F : DNF) : Prop :=
  ∀ t ∈ F, t.card ≤ k

/-- Regard a clause as a DNF with one singleton term for each literal. -/
def DNF.ofClause (C : CNFClause) : DNF :=
  C.toFinset.image (fun l => {l})

/-- Negate a conjunction by taking the disjunction of its negated literals. -/
def Term.negatedDNF (t : Term) : DNF :=
  t.image (fun l => {(l.1, !l.2)})

@[simp]
theorem DNF.satisfies_ofClause {a : Nat → Bool} {C : CNFClause} :
    (ofClause C).Satisfies a ↔ C.Satisfies a := by
  constructor
  · rintro ⟨t, ht, hs⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp ht
    exact ⟨l, List.mem_toFinset.mp hl, hs l (Finset.mem_singleton_self l)⟩
  · rintro ⟨l, hl, hs⟩
    refine ⟨{l}, Finset.mem_image.mpr ⟨l, List.mem_toFinset.mpr hl, rfl⟩, ?_⟩
    simpa [Term.Satisfies] using hs

private theorem satisfies_insert {a : Nat → Bool} {F : DNF} {t : Term} :
    DNF.Satisfies a (insert t F) ↔ t.Satisfies a ∨ F.Satisfies a := by
  simp only [DNF.Satisfies, Finset.mem_insert]
  constructor
  · rintro ⟨s, rfl | hs, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, h⟩
  · rintro (h | ⟨s, hs, h⟩)
    · exact ⟨t, Or.inl rfl, h⟩
    · exact ⟨s, Or.inr hs, h⟩

private theorem satisfies_literal_insert {a : Nat → Bool} {F : DNF} {l : Nat × Bool} :
    DNF.Satisfies a (insert {l} F) ↔ CNFLiteral.Satisfies a l ∨ F.Satisfies a := by
  rw [satisfies_insert]
  simp [Term.Satisfies]

private theorem satisfies_union {a : Nat → Bool} {F G : DNF} :
    DNF.Satisfies a (F ∪ G) ↔ F.Satisfies a ∨ G.Satisfies a := by
  simp only [DNF.Satisfies, Finset.mem_union]
  constructor
  · rintro ⟨t, ht | ht, hs⟩
    · exact Or.inl ⟨t, ht, hs⟩
    · exact Or.inr ⟨t, ht, hs⟩
  · rintro (⟨t, ht, hs⟩ | ⟨t, ht, hs⟩)
    · exact ⟨t, Or.inl ht, hs⟩
    · exact ⟨t, Or.inr ht, hs⟩

private theorem not_satisfies_both {a : Nat → Bool} {l : Nat × Bool}
    (h : CNFLiteral.Satisfies a (l.1, !l.2)) (hl : CNFLiteral.Satisfies a l) : False := by
  rcases l with ⟨x, b⟩
  cases b <;> cases e : a x <;> simp_all

/-- A single axiom or rule application whose premises occur among the earlier lines.
The line width is enforced separately by `IsProof`. -/
inductive Step (φ : CNF) (earlier : List DNF) : DNF → Prop
  /-- Insert a clause of the input CNF as a line. -/
  | ax {C : CNFClause} : C ∈ φ → Step φ earlier (DNF.ofClause C)
  /-- Weakening adds one literal disjunct. -/
  | weaken {F : DNF} {l : Nat × Bool} : F ∈ earlier → Step φ earlier (insert {l} F)
  /-- AND-introduction: each literal of a nonempty term has a premise with the same context. -/
  | andIntro {F : DNF} {t : Term} :
      t.Nonempty → (∀ l ∈ t, insert {l} F ∈ earlier) → Step φ earlier (insert t F)
  /-- AND-elimination replaces a conjunction by one of its literals. -/
  | andElim {F : DNF} {t : Term} {l : Nat × Bool} :
      l ∈ t → insert t F ∈ earlier → Step φ earlier (insert {l} F)
  /-- Cut resolves a nonempty term against the disjunction of its negated literals. -/
  | cut {F G : DNF} {t : Term} :
      t.Nonempty → insert t F ∈ earlier → G ∪ t.negatedDNF ∈ earlier → Step φ earlier (F ∪ G)

/-- Each legal step preserves truth when the axioms and all earlier lines are true. -/
theorem Step.satisfies {φ : CNF} {earlier : List DNF} {F : DNF} {a : Nat → Bool}
    (h : Step φ earlier F) (hφ : φ.Satisfies a) (hprev : ∀ D ∈ earlier, DNF.Satisfies a D) :
    F.Satisfies a := by
  cases h with
  | ax hC => exact DNF.satisfies_ofClause.mpr (hφ _ hC)
  | weaken hF => exact satisfies_literal_insert.mpr (Or.inr (hprev _ hF))
  | @andIntro G t _ ht =>
      apply satisfies_insert.mpr
      by_cases hG : G.Satisfies a
      · exact Or.inr hG
      · exact Or.inl fun l hl => (satisfies_literal_insert.mp (hprev _ (ht l hl))).resolve_right hG
  | andElim hl hF =>
      apply satisfies_literal_insert.mpr
      exact (satisfies_insert.mp (hprev _ hF)).imp (fun ht => ht _ hl) id
  | @cut G H t _ hG hH =>
      apply satisfies_union.mpr
      by_cases h₁ : G.Satisfies a
      · exact Or.inl h₁
      · by_cases h₂ : H.Satisfies a
        · exact Or.inr h₂
        · have ht := (satisfies_insert.mp (hprev _ hG)).resolve_right h₁
          obtain ⟨s, hs, hsat⟩ := (satisfies_union.mp (hprev _ hH)).resolve_left h₂
          obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hs
          exact False.elim (not_satisfies_both (hsat _ (Finset.mem_singleton_self _)) (ht l hl))

/-- A finite trace is valid if each successive line is a legal step from its strict prefix
and meets the width bound. -/
inductive IsProof (φ : CNF) (k : Nat) : List DNF → Prop
  /-- The empty trace needs no inference steps. -/
  | nil : IsProof φ k []
  /-- Append one bounded-width inference from earlier lines. -/
  | snoc {earlier : List DNF} {F : DNF} :
      IsProof φ k earlier → Step φ earlier F → F.WidthLE k → IsProof φ k (earlier ++ [F])

/-- Every line of a valid proof holds under any satisfying assignment of the input CNF. -/
theorem IsProof.satisfies {φ : CNF} {k : Nat} {lines : List DNF} {a : Nat → Bool}
    (h : IsProof φ k lines) (hφ : φ.Satisfies a) : ∀ F ∈ lines, DNF.Satisfies a F := by
  induction h with
  | nil => simp
  | snoc _ hstep _ ih =>
      intro F hF
      rw [List.mem_append, List.mem_singleton] at hF
      rcases hF with hf | rfl
      · exact ih F hf
      · exact hstep.satisfies hφ ih

/-- A valid Res(k) trace whose final line is the empty disjunction. -/
structure Refutation (φ : CNF) (k : Nat) where
  /-- All lines preceding the final empty line. -/
  earlier : List DNF
  /-- The trace, including its final line, satisfies the Res(k) rules. -/
  valid : IsProof φ k (earlier ++ [∅])

/-- The size of a refutation is its number of lines, including the final empty line. -/
def Refutation.size {φ : CNF} {k : Nat} (r : Refutation φ k) : Nat :=
  r.earlier.length + 1

/-- Res(k) is sound: a formula with a refutation has no satisfying assignment. -/
theorem Refutation.not_cnfSat {φ : CNF} {k : Nat} (r : Refutation φ k) : ¬ CNFSat φ := by
  rw [cnfSat_iff_exists_satisfies]
  rintro ⟨a, hφ⟩
  have h := r.valid.satisfies hφ ∅ (by simp)
  simp [DNF.Satisfies] at h

private theorem Step.weakenEarlier {φ : CNF} {earlier later : List DNF} {F : DNF}
    (h : Step φ earlier F) (hmem : ∀ D ∈ earlier, D ∈ later) : Step φ later F := by
  cases h with
  | ax hC => exact .ax hC
  | weaken hF => exact .weaken (hmem _ hF)
  | andIntro ht hF => exact .andIntro ht fun l hl => hmem _ (hF l hl)
  | andElim hl hF => exact .andElim hl (hmem _ hF)
  | cut ht hF hG => exact .cut ht (hmem _ hF) (hmem _ hG)

private theorem IsProof.append {φ : CNF} {k : Nat} {xs ys : List DNF}
    (hx : IsProof φ k xs) (hy : IsProof φ k ys) : IsProof φ k (xs ++ ys) := by
  induction hy with
  | nil => simpa using hx
  | snoc _ hstep hwidth ih =>
      rw [← List.append_assoc]
      exact ih.snoc (hstep.weakenEarlier fun _ h => List.mem_append.mpr (Or.inr h)) hwidth

private theorem ofClause_widthLE {C : CNFClause} {k : Nat} (hk : 1 ≤ k) :
    (DNF.ofClause C).WidthLE k := by
  intro t ht
  obtain ⟨l, _, rfl⟩ := Finset.mem_image.mp ht
  simpa using hk

private theorem ofClause_split {C : CNFClause} {l : Nat × Bool} (h : l ∈ C) :
    insert {l} (DNF.ofClause (C.filter (· ≠ l))) = DNF.ofClause C := by
  ext t
  simp only [DNF.ofClause, Finset.mem_insert, Finset.mem_image, List.mem_toFinset,
    List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro (rfl | ⟨m, ⟨hm, _⟩, rfl⟩)
    · exact ⟨l, h, rfl⟩
    · exact ⟨m, hm, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    by_cases he : m = l
    · exact Or.inl (by rw [he])
    · exact Or.inr ⟨m, ⟨hm, he⟩, rfl⟩

private theorem ofClause_resolvent (x : Nat) (C D : CNFClause) :
    DNF.ofClause (CNFClause.resolvent x C D) =
      DNF.ofClause (C.filter (· ≠ (x, true))) ∪ DNF.ofClause (D.filter (· ≠ (x, false))) := by
  simp [CNFClause.resolvent, DNF.ofClause, List.toFinset_append, Finset.image_union]

/-- Ordinary resolution admits a Res(k) trace for any `k ≥ 1`.
An ordinary resolution step is a cut on a singleton term. -/
theorem proof_of_resolutionDerivable {φ : CNF} {C : CNFClause} {k : Nat}
    (h : φ.ResolutionDerivable C) (hk : 1 ≤ k) :
    ∃ earlier, IsProof φ k (earlier ++ [DNF.ofClause C]) := by
  induction h with
  | ax hC => exact ⟨[], .snoc .nil (.ax hC) (ofClause_widthLE hk)⟩
  | @resolve C D x _ _ hC hD ihC ihD =>
      obtain ⟨xs, hp⟩ := ihC
      obtain ⟨ys, hq⟩ := ihD
      let left := xs ++ [DNF.ofClause C]
      let right := ys ++ [DNF.ofClause D]
      let F := DNF.ofClause (C.filter (· ≠ (x, true)))
      let G := DNF.ofClause (D.filter (· ≠ (x, false)))
      have hprem : insert {(x, true)} F ∈ left ++ right := by
        change insert {(x, true)} (DNF.ofClause (C.filter (· ≠ (x, true)))) ∈ left ++ right
        rw [ofClause_split hC]
        exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (by simp))))
      have hn : ({(x, true)} : Term).negatedDNF = {{(x, false)}} := by
        simp [Term.negatedDNF]
      have hnprem : G ∪ ({(x, true)} : Term).negatedDNF ∈ left ++ right := by
        rw [hn, Finset.union_comm, Finset.singleton_union]
        change insert {(x, false)} (DNF.ofClause (D.filter (· ≠ (x, false)))) ∈ left ++ right
        rw [ofClause_split hD]
        exact List.mem_append.mpr (Or.inr (List.mem_append.mpr (Or.inr (by simp))))
      have hcut : Step φ (left ++ right) (DNF.ofClause (CNFClause.resolvent x C D)) := by
        rw [ofClause_resolvent]
        exact .cut (t := {(x, true)}) (by simp) hprem hnprem
      exact ⟨left ++ right, (hp.append hq).snoc hcut (ofClause_widthLE hk)⟩

/-- At every positive width, a Res(k) refutation exists exactly for unsatisfiable CNFs.
This equivalence concerns existence, not preservation of the number of lines. -/
theorem refutable_iff_not_cnfSat {φ : CNF} {k : Nat} (hk : 1 ≤ k) :
    Nonempty (Refutation φ k) ↔ ¬ CNFSat φ := by
  constructor
  · rintro ⟨r⟩
    exact r.not_cnfSat
  · intro h
    obtain ⟨earlier, htrace⟩ :=
      proof_of_resolutionDerivable (CNF.resolutionDerivable_nil_of_not_cnfSat h) hk
    exact ⟨⟨earlier, by simpa [DNF.ofClause] using htrace⟩⟩

end Cslib.Logic.LegacyPL.ResK

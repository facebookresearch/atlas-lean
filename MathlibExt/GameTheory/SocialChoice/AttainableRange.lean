/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SocialChoice.GibbardSatterthwaite
public import Mathlib.Data.Set.Image
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Piecewise
import Mathlib.Tactic.FinCases

/-!
# Strategy-proof choice on the attainable alternatives

The range is taken over *all* profiles of strict rankings. A voter's favorite in that range
need not be the voter's favorite on the whole slate. At range size two, a monotone family of
winning coalitions need not be the family determined by a single voter.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 13.4.2, p. 220, treats onto rules. Exercise 13.10,
p. 232, asks for the range version and sharpness at two. The reduction, precise range conclusion
and binary characterization are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.AttainableRange

open GibbardSatterthwaiteWanted Finset

variable {A V : Type*}

private lemma preserve [Finite V] {F : SocialChoiceFunction A V} (sp : IsStrategyProof F)
    (P Q : Profile A V) (keep : ∀ i b, b ∈ Set.range F → (P i).lt (F P) b → (Q i).lt (F P) b) :
    F Q = F P := by
  classical
  let _ := Fintype.ofFinite V
  have step (s : Finset V) : F (s.piecewise Q P) = F P := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      let old := s.piecewise Q P
      let new := (insert i s).piecewise Q P
      have hd : DiffAtMostAt new old i := fun _ hj => piecewise_insert_of_ne _ _ _ hj
      have hold : F old = F P := ih
      have ho : old i = P i := piecewise_eq_of_notMem _ _ _ hi
      have hn : new i = Q i := piecewise_insert_self ..
      change F new = F P
      by_contra ne
      have aa := sp old i new fun j hj => (hd j hj).symm
      have bb := sp new i old hd
      rw [hold, ho] at aa; rw [hold, hn] at bb
      exact bb (keep i (F new) ⟨new, rfl⟩ (((P i).total (Ne.symm ne)).resolve_right aa))
  simpa using step univ

/-- **A strategy-proof rule depends only on comparisons inside its range.**
For a finite electorate, let a deterministic strategy-proof rule operate on all strict full
rankings of the alternatives. If two profiles agree voter by voter on every pair of attainable
outcomes, the selected outcome is the same. Positions of alternatives never selected by the
rule can differ arbitrarily. No cardinality assumption on the alternative set is needed here.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.10, p. 232, asks to weaken the onto hypothesis;
this invariance under changes outside the range is proved here. -/
theorem range_agreement [Finite V] {F : SocialChoiceFunction A V} (sp : IsStrategyProof F)
    (P Q : Profile A V) (same : ∀ i a b, a ∈ Set.range F → b ∈ Set.range F →
      ((P i).lt a b ↔ (Q i).lt a b)) : F Q = F P :=
  preserve sp P Q fun i b hb => (same i (F P) b ⟨P, rfl⟩ hb).mp

private def restrictOrder (S : Set A) (p : StrictTotalOrder A) : StrictTotalOrder S where
  lt a b := p.lt a.val b.val
  irrefl _ := p.irrefl _
  trans := p.trans
  total := fun h => p.total (fun he => h (Subtype.ext he))

-- Paste a range ranking above the omitted alternatives. The fixed order is used only to
-- complete ballots, not as a tie-break for the rule or a restriction on the voter's input.
private noncomputable def completeOrder (S : Set A) (base : StrictTotalOrder A)
    (o : StrictTotalOrder S) : StrictTotalOrder A := by
  classical
  let r := fun a b => if ha : a ∈ S then if hb : b ∈ S then o.lt ⟨a, ha⟩ ⟨b, hb⟩ else True
    else if b ∈ S then False else base.lt a b
  refine ⟨r, ?_, ?_, ?_⟩
  · intro a; by_cases h : a ∈ S <;> simp [r, h, o.irrefl, base.irrefl]
  · intro a b c hab hbc
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S <;>
      simp only [r, ha, hb, hc, ↓reduceDIte, ↓reduceIte] at hab hbc ⊢ <;>
      first | exact o.trans hab hbc | exact base.trans hab hbc
  · intro a b ne
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
      simp only [r, ha, hb, ↓reduceDIte, ↓reduceIte, or_true, true_or]
    · exact o.total (fun e => ne (congrArg Subtype.val e))
    · exact base.total ne

private lemma complete_inside (S : Set A) (base : StrictTotalOrder A) (o : StrictTotalOrder S)
    (a b : S) : (completeOrder S base o).lt a.val b.val ↔ o.lt a b := by
  classical
  simp [StrictTotalOrder.lt, completeOrder, a.property, b.property]

private noncomputable def referenceOrder (A : Type*) [Finite A] : StrictTotalOrder A := by
  classical
  let _ := Fintype.ofFinite A
  let e := Fintype.equivFin A
  exact ⟨fun x y => e x < e y, fun x => lt_irrefl _, fun h g => h.trans g,
    fun ne => lt_or_gt_of_ne (e.injective.ne ne)⟩

/-- **Gibbard–Satterthwaite with three attainable alternatives.**
Let a finite nonempty electorate have unrestricted strict rankings of a finite slate. Let a
resolute strategy-proof rule attain at least three distinct outcomes. There is one fixed voter
who, at every profile, ranks the chosen outcome above every *other attainable* alternative.
The rule need not select a favorite from the whole slate when some alternatives are unattainable.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Theorem 13.4.2, p. 220, states the onto theorem. Exercise
13.10, p. 232, asks for the weaker range hypothesis; this precise range-relative conclusion
and its reduction to the onto theorem are proved here. -/
theorem dictator_on_range [Finite A] [Finite V] [Nonempty V] (F : SocialChoiceFunction A V)
    (sp : IsStrategyProof F) (three : ∃ a b c : Set.range F, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    ∃ d : V, ∀ P b, b ∈ Set.range F → b ≠ F P → (P d).lt (F P) b := by
  classical
  let S := Set.range F
  let extend := fun (p : Profile S V) (i : V) => completeOrder S (referenceOrder A) (p i)
  let cut := fun (P : Profile A V) (i : V) => restrictOrder S (P i)
  let G : SocialChoiceFunction S V := fun p => ⟨F (extend p), ⟨extend p, rfl⟩⟩
  have factor (P : Profile A V) : (G (cut P)).val = F P := by
    apply range_agreement sp
    intro i a b ha hb
    exact (complete_inside S _ (cut P i) ⟨a, ha⟩ ⟨b, hb⟩).symm
  have onto : IsOnto G := by
    rintro ⟨b, P, rfl⟩; exact ⟨cut P, Subtype.ext (factor P)⟩
  have truthful : IsStrategyProof G := by
    intro p i q diff gain
    have hd : DiffAtMostAt (extend p) (extend q) i := fun j hj =>
      congrArg (completeOrder S (referenceOrder A)) (diff j hj)
    exact sp _ i _ hd ((complete_inside S _ (p i) (G q) (G p)).mpr gain)
  obtain ⟨d, hd⟩ := gibbard_satterthwaite_general three G onto truthful
  refine ⟨d, fun P b hb hne => ?_⟩
  have other : (⟨b, hb⟩ : S) ≠ G (cut P) := fun e => hne ((congrArg Subtype.val e).trans (factor P))
  have h := hd (cut P) ⟨b, hb⟩ other
  change (P d).lt (G (cut P)).val b at h; rwa [factor P] at h

/-- **Strategy-proofness is equivalent to dictatorship on a range of size at least three.**
For unrestricted strict preferences, finite alternatives and finitely many nonempty voters,
suppose a resolute rule can produce three distinct outcomes. Truthful voting prevents every
unilateral gain if and only if a fixed voter always receives their favorite among all outcomes
attainable at some profile. The alternatives outside this set are not included in the maximization.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.10, p. 232, asks for the range extension of
Theorem 13.4.2. Both directions of this range-relative formulation are proved here. -/
theorem strategyProof_iff_range [Finite A] [Finite V] [Nonempty V] (F : SocialChoiceFunction A V)
    (three : ∃ a b c : Set.range F, a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    IsStrategyProof F ↔ ∃ d : V, ∀ P b, b ∈ Set.range F → b ≠ F P → (P d).lt (F P) b := by
  refine ⟨fun sp => dictator_on_range F sp three, ?_⟩
  rintro ⟨d, hd⟩ P i Q away gain
  have ne : F Q ≠ F P := fun e => (P i).irrefl _ (e ▸ gain)
  have old := hd P (F Q) ⟨Q, rfl⟩ ne
  by_cases he : d = i
  · subst i; exact (P d).irrefl _ ((P d).trans gain old)
  · have new := hd Q (F P) ⟨P, rfl⟩ ne.symm
    rw [← away d he] at new; exact (P d).irrefl _ ((P d).trans old new)

/-- **A missing alternative rules out a global dictator.**
On a finite slate with unrestricted strict ballots, a deterministic rule omitting even one
alternative from its image cannot always choose a fixed voter's overall favorite. This
holds without assuming strategy-proofness, and does not preclude dictatorship on the image.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.10, p. 232, asks about the image of the rule.
This distinction from global dictatorship, using the definition on p. 220, is proved here. -/
theorem missing_not_global [Finite A] (F : SocialChoiceFunction A V) {a : A}
    (ha : a ∉ Set.range F) :
    ¬ IsDictatorial F := by
  classical
  rintro ⟨d, hd⟩
  let S : Set A := {a}
  let p := completeOrder S (referenceOrder A) (restrictOrder S (referenceOrder A))
  let P : Profile A V := fun _ => p
  have he : F P ≠ a := fun e => ha ⟨P, e⟩
  have wrong := hd P a he.symm
  change p.lt (F P) a at wrong
  simp [GibbardSatterthwaiteWanted.StrictTotalOrder.lt, p, completeOrder, S, he] at wrong

private def binaryOrder (b : Bool) : StrictTotalOrder Bool where
  lt x y := x = b ∧ y ≠ b
  irrefl _ h := h.2 h.1
  trans := fun h g => False.elim (h.2 g.1)
  total := by intro a c ne; cases b <;> cases a <;> cases c <;> simp_all

private noncomputable def ballots (S : Set V) : Profile Bool V := by
  classical exact fun i => binaryOrder (decide (i ∈ S))

private def supporters (P : Profile Bool V) : Set V := {i | (P i).lt true false}

private lemma support_ballots (S : Set V) : supporters (ballots S) = S := by
  classical
  ext i; by_cases h : i ∈ S <;> simp [supporters, ballots, binaryOrder, h, StrictTotalOrder.lt]

private lemma ballots_support (P : Profile Bool V) : ballots (supporters P) = P := by
  classical
  funext i; apply MathlibExt.Order.StrictTotalOrder.ext; funext a b; apply propext
  have ha := (P i).total (by decide : true ≠ false)
  have hz : ¬ ((P i).lt true false ∧ (P i).lt false true) := fun h =>
    (P i).irrefl _ ((P i).trans h.1 h.2)
  cases a <;> cases b <;> by_cases ht : (P i).lt true false <;>
    simp_all [ballots, supporters, binaryOrder, (P i).irrefl]

/-- **Binary strategy-proof rules are exactly upward-closed coalition rules.**
For a finite electorate deciding between two alternatives, use true for the designated option.
Its supporters are exactly the voters ranking it above false. A family of coalitions defines
a rule electing true precisely for members of that family. The rule is strategy-proof if and
only if every superset of a winning coalition is also winning. No anonymity, neutrality or
surjectivity is imposed. Every binary strict profile is determined by its supporter set.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.10, p. 232, asks why two outcomes do not
suffice. This complete characterization of binary rules is derived here. -/
theorem binary_characterization [Finite V] (F : SocialChoiceFunction Bool V) :
    IsStrategyProof F ↔ ∃ W : Set (Set V), (∀ S T, S ⊆ T → S ∈ W → T ∈ W) ∧
      ∀ P, F P = true ↔ {i | (P i).lt true false} ∈ W := by
  classical
  constructor
  · intro sp
    let W : Set (Set V) := {S | F (ballots S) = true}
    refine ⟨W, ?_, fun P => ?_⟩
    · intro S T sub win
      change F (ballots S) = true at win
      have eq := preserve sp (ballots S) (ballots T) (by
        intro i b _ h; rw [win] at h ⊢
        cases b with
        | true => exact ((ballots S i).irrefl true h).elim
        | false =>
          have hs : i ∈ supporters (ballots S) := h
          change i ∈ supporters (ballots T); rw [support_ballots] at hs ⊢; exact sub hs)
      exact eq.trans win
    · change F P = true ↔ F (ballots (supporters P)) = true
      rw [ballots_support]
  · rintro ⟨W, mono, rule⟩ P i Q hd gain
    have inc (left right : Profile Bool V) (away : DiffAtMostAt left right i)
        (at_i : i ∈ supporters left → i ∈ supporters right) :
        supporters left ⊆ supporters right := by
      intro j hj; by_cases e : j = i
      · subst j; exact at_i hj
      · change (right j).lt true false; rw [← away j e]; exact hj
    cases hP : F P <;> cases hQ : F Q <;> rw [hP, hQ] at gain
    · exact (P i).irrefl _ gain
    · have sub := inc Q P (fun j e => (hd j e).symm) (fun _ => gain)
      have he := (rule P).mpr (mono _ _ sub ((rule Q).mp hQ)); simp [hP] at he
    · have sub := inc P Q hd (fun h => ((P i).irrefl _ ((P i).trans gain h)).elim)
      have he := (rule Q).mpr (mono _ _ sub ((rule P).mp hP)); simp [hQ] at he
    · exact (P i).irrefl _ gain

/-- **Two attainable outcomes do not force a dictator.**
For two voters with strict rankings of two alternatives, consider the rule choosing true only
when both voters prefer true to false. It takes both values, allows no profitable unilateral
misreport, and does not always follow either voter's first choice. Since its image is the full
binary slate, it is not a dictatorship even relative to its image.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, Exercise 13.10, p. 232, asks to show sharpness at two.
The two-voter unanimity example and these checks are supplied here. -/
theorem binary_sharp : ∃ F : SocialChoiceFunction Bool (Fin 2),
    (∀ P, F P = true ↔ ∀ i, (P i).lt true false) ∧ IsOnto F ∧ IsStrategyProof F ∧
    ¬ IsDictatorial F := by
  classical
  let F : SocialChoiceFunction Bool (Fin 2) := fun P => decide (∀ i, (P i).lt true false)
  have rule (P) : F P = true ↔ ∀ i, (P i).lt true false := by simp [F]
  refine ⟨F, rule, ?_, (binary_characterization F).mpr ?_, ?_⟩
  · intro b; refine ⟨fun _ => binaryOrder b, ?_⟩
    cases b <;> simp [F, binaryOrder, StrictTotalOrder.lt]
  · refine ⟨{S | ∀ i, i ∈ S}, fun S T sub win i => sub (win i), fun P => rule P⟩
  · rintro ⟨d, hd⟩
    let P := ballots ({d} : Set (Fin 2))
    obtain ⟨j, hj⟩ := exists_ne d
    have hf : F P = false := by
      apply Bool.eq_false_iff.mpr; intro win
      have m : j ∈ supporters P := (rule P).mp win j
      change j ∈ supporters (ballots {d}) at m; rw [support_ballots] at m; exact hj m
    have pref : (P d).lt true false := by
      change d ∈ supporters (ballots {d}); rw [support_ballots]; exact Set.mem_singleton _
    have bad := hd P true (by rw [hf]; decide)
    rw [hf] at bad; exact (P d).irrefl _ ((P d).trans pref bad)

end MathlibExt.GameTheory.SocialChoice.AttainableRange

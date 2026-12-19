/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import MathlibExt.GameTheory.Matching.RuralHospitals
import Mathlib.Tactic

/-!
# Preference directions on alternating stable-matching cycles

**Each changed cycle has one strict preference direction on each side.**
Compare two stable partial matchings of the same finite market with strict preferences over
partners and remaining single. Follow the first matching from side A to B, then the second
back to A. This is a permutation when common singles are fixed. On each changed cycle all
A participants favor the same matching and both of their B partners favor the other.
The theorems do not compare different cycles; the test file gives an example where two cycles
favor opposite matchings.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.2, p. 189, asks for opposite preferences
along the preferred matching. The permutation and cycle results for finite markets with
singles are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.Matching.CyclePolarity

open MathlibExt.Order MathlibExt.GameTheory.Matching.RuralHospitals

variable {A B : Type*} {p : MPrefsSingle A B} {q : WPrefsSingle A B} {μ ν : A ≃. B}

private abbrev hop (μ ν : A ≃. B) (a : A) : A := ((μ a).bind ν.symm).getD a

-- A strict improvement over an individually rational assignment cannot be to singlehood.
private theorem has_partner {a : A} (stable : IsStableSingle p q ν) (ha : (p a).lt (μ a) (ν a)) :
    (μ a).isSome := by
  cases e : μ a with
  | none => exact ((stable.1 a) (e ▸ ha)).elim
  | some b => rfl

-- On a preferred edge of μ, the other endpoint must favor its ν partner, or block ν.
private theorem across {a : A} {b : B} (stable : IsStableSingle p q ν) (edge : μ a = some b)
    (ha : (p a).lt (μ a) (ν a)) : (q b).lt (ν.symm b) (μ.symm b) := by
  have eq := μ.eq_some_iff.mpr edge
  have ne : ν.symm b ≠ some a := by
    intro back; have same := ν.eq_some_iff.mp back
    rw [edge, same] at ha; exact (p a).irrefl _ ha
  rw [eq]; apply ((q b).total ne).resolve_right
  exact fun h => stable.2.2 a b ⟨edge ▸ ha, h⟩

variable [Finite A] [Finite B]

private theorem undo (hμ : IsStableSingle p q μ) (hν : IsStableSingle p q ν) (a : A) :
    hop ν μ (hop μ ν a) = a := by
  cases m : μ a with
  | none =>
    have other : ν a = none := by
      cases e : ν a with
      | none => rfl
      | some b =>
        have yes : (ν a).isSome := by simp [e]
        have := (isSome_iff_of_isStableSingle hμ hν a).mpr yes
        simp [m] at this
    simp [hop, m, other]
  | some b =>
    have back := μ.eq_some_iff.mpr m
    have yes : (μ.symm b).isSome := by simp [back]
    obtain ⟨a', step⟩ :=
      Option.isSome_iff_exists.mp ((isSome_symm_iff_of_isStableSingle hμ hν b).mp yes)
    simp [hop, m, step, ν.eq_some_iff.mp step, back]

/-- **Permutation traced by alternating partner edges.**
Let $M,N$ be stable partial one-to-one assignments for the same strict preferences on two
finite sides A and B, including each participant's ranking of being single. From $a$ on A,
follow its $M$ edge to B, then the inverse $N$ edge back to A; a single stays put. The
result is a permutation on A, inverted by exchanging $M,N$. Side sizes need not agree.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.2, p. 189, asks for a partner-preference
comparison. This permutation on a finite market with singles is constructed here. -/
def alternating (hμ : IsStableSingle p q μ) (hν : IsStableSingle p q ν) : Equiv.Perm A where
  toFun a := ((μ a).bind ν.symm).getD a
  invFun a := ((ν a).bind μ.symm).getD a
  left_inv a := by exact undo hμ hν a
  right_inv a := by exact undo hν hμ a

/-- **Fixed points are exactly the unchanged assignments.**
For two stable partial matchings $M,N$ on finite sides with the same strict preferences,
a participant on A is fixed by the alternating permutation if and only if its two assigned
partners agree, including the case of being single in both.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.2, p. 189, compares distinct matchings;
the fixed-point and single-participant boundary characterization is proved here. -/
theorem fixed_iff (hμ : IsStableSingle p q μ) (hν : IsStableSingle p q ν) (a : A) :
    alternating hμ hν a = a ↔ μ a = ν a := by
  cases m : μ a with
  | none =>
    have h := isSome_iff_of_isStableSingle hμ hν a
    cases n : ν a <;> simp_all [alternating]
  | some b =>
    have yes : (μ.symm b).isSome := by simp [μ.eq_some_iff.mpr m]
    obtain ⟨a', n⟩ :=
      Option.isSome_iff_exists.mp ((isSome_symm_iff_of_isStableSingle hμ hν b).mp yes)
    simp only [alternating, Equiv.coe_fn_mk, m, Option.bind_some, n, Option.getD_some]
    exact ⟨fun e => e ▸ (ν.eq_some_iff.mp n).symm,
      fun e => Option.some_injective _ (n.symm.trans (ν.eq_some_iff.mpr e.symm))⟩

private theorem forward (hμ : IsStableSingle p q μ) (hν : IsStableSingle p q ν) {a : A}
    (ha : (p a).lt (μ a) (ν a)) : let a' := alternating hμ hν a; (p a').lt (μ a') (ν a') := by
  obtain ⟨b, m⟩ := Option.isSome_iff_exists.mp (has_partner hν ha)
  have hb := across hν m ha
  have sμ := (isStableSingle_symm_iff p q μ).mpr hμ
  obtain ⟨a', n⟩ := Option.isSome_iff_exists.mp (has_partner sμ hb)
  have hh := across sμ n hb
  simpa [alternating, m, n] using hh

/-- **Strict improvement propagates throughout an alternating cycle.**
Fix two stable matchings $M,N$ in a finite two-sided market with strict preferences and
an outside option. If A participants $a,a'$ lie on the same alternating cycle, then
$a$ strictly prefers its $M$ assignment to its $N$ assignment exactly when $a'$ does.
This compares the partners in these two matchings, not all possible partners.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.2, p. 189, asks for the preference comparison
across a matched pair. Propagation around the full finite cycle is proved here. -/
theorem sameCycle_prefers_iff (hμ : IsStableSingle p q μ) (hν : IsStableSingle p q ν) {a a' : A}
    (cyc : (alternating hμ hν).SameCycle a a') :
    (p a).lt (μ a) (ν a) ↔ (p a').lt (μ a') (ν a') := by
  have prop {x y : A} (c : (alternating hμ hν).SameCycle x y) (h : (p x).lt (μ x) (ν x)) :
      (p y).lt (μ y) (ν y) := by
    obtain ⟨k, rfl⟩ := c.exists_nat_pow_eq
    clear c
    induction k with
    | zero => simpa using h
    | succ k ih => simpa only [pow_succ', Equiv.Perm.mul_apply] using forward hμ hν ih
  exact ⟨prop cyc, prop cyc.symm⟩

private theorem at_first_edge (hμ : IsStableSingle p q μ) (hν : IsStableSingle p q ν)
    {a : A} {b : B} (m : μ a = some b) : (p a).lt (μ a) (ν a) ↔ (q b).lt (ν.symm b) (μ.symm b) := by
  refine ⟨across hν m, fun hb => ?_⟩
  have sμ := (isStableSingle_symm_iff p q μ).mpr hμ
  obtain ⟨a', n⟩ := Option.isSome_iff_exists.mp (has_partner sμ hb)
  have ha' := across sμ n hb
  have cyc := ((Equiv.Perm.SameCycle.refl (alternating hμ hν) a).apply_right)
  have nxt : alternating hμ hν a = a' := by simp [alternating, m, n]
  rw [nxt] at cyc
  exact (sameCycle_prefers_iff hμ hν cyc).mpr ha'

/-- **Opposite preferences at both partners of a changed participant.**
Let $M,N$ be stable partial matchings on finite sides A and B for the same strict orders,
with being single included. Suppose $a$ and $b$ are partners in either $M$ or $N$. Then
$a$ strictly favors $M$ over $N$ if and only if $b$ strictly favors $N$ over $M$.

Sources: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.2, p. 189, asks for the forward direction
on an $M$ edge. The converse follows from the bijection lemma of D. Gale and M. Sotomayor,
"Ms. Machiavelli and the Stable Matching Problem", *Amer. Math. Monthly* 92 (1985), 261–268,
Lemma 1, p. 263 (not read; unverified). -/
theorem edge_prefers_iff (hμ : IsStableSingle p q μ) (hν : IsStableSingle p q ν) {a : A} {b : B}
    (m : μ a = some b ∨ ν a = some b) : (p a).lt (μ a) (ν a) ↔ (q b).lt (ν.symm b) (μ.symm b) := by
  rcases m with m | n
  · exact at_first_edge hμ hν m
  · exact (at_first_edge ((isStableSingle_symm_iff p q ν).mpr hν)
      ((isStableSingle_symm_iff p q μ).mpr hμ) (ν.eq_some_iff.mpr n)).symm

/-- **Both matchings give bijections between the oppositely improving groups.**
For stable partial matchings $M,N$ in a finite market with the same strict orders including
singlehood, take the group of A participants preferring $M$ and the group of B participants
preferring $N$. Sending an A participant to its partner under either $M$ or $N$ gives a
bijection onto the latter group: no improving participant is single under either assignment.
The target uses `some` to embed the B group in the space of optional partners.

Sources: D. Gale and M. Sotomayor, "Ms. Machiavelli and the Stable Matching Problem",
*Amer. Math. Monthly* 92 (1985), 261–268, Lemma 1, p. 263 (not read; unverified), gives these
bijections for stable matchings with unmatched agents treated as self-matched.
A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.2, p. 189, asks about partners under $M$. -/
theorem improving_bijections (hμ : IsStableSingle p q μ) (hν : IsStableSingle p q ν) :
    let S := {a | (p a).lt (μ a) (ν a)}
    let T := {b | (q b).lt (ν.symm b) (μ.symm b)}
    Set.BijOn (fun a => μ a) S (some '' T) ∧ Set.BijOn (fun a => ν a) S (some '' T) := by
  intro S T
  have one (χ : A ≃. B) (choice : χ = μ ∨ χ = ν) : Set.BijOn (fun a => χ a) S (some '' T) := by
    have left {a : A} (h : a ∈ S) : ∃ b, χ a = some b := by
      apply Option.isSome_iff_exists.mp
      have haveM := has_partner hν h
      rcases choice with rfl | rfl
      · exact haveM
      · exact (isSome_iff_of_isStableSingle hμ hν a).mp haveM
    have right {b : B} (h : b ∈ T) : ∃ a, χ.symm b = some a := by
      apply Option.isSome_iff_exists.mp
      have haveN := has_partner ((isStableSingle_symm_iff p q μ).mpr hμ) h
      rcases choice with rfl | rfl
      · exact (isSome_symm_iff_of_isStableSingle hμ hν b).mpr haveN
      · exact haveN
    have edge {a b} (e : χ a = some b) : a ∈ S ↔ b ∈ T := by
      apply edge_prefers_iff hμ hν
      rcases choice with rfl | rfl
      · exact Or.inl e
      · exact Or.inr e
    refine ⟨?_, ?_, ?_⟩
    · intro a ha; obtain ⟨b, e⟩ := left ha; exact ⟨b, (edge e).mp ha, e.symm⟩
    · intro a ha a' _ same; obtain ⟨b, e⟩ := left ha
      exact Option.some_injective _ ((χ.eq_some_iff.mpr e).symm.trans
        (χ.eq_some_iff.mpr (same.symm.trans e)))
    · rintro _ ⟨b, hb, rfl⟩; obtain ⟨a, e⟩ := right hb
      exact ⟨a, (edge (χ.eq_some_iff.mp e)).mpr hb, χ.eq_some_iff.mp e⟩
  exact ⟨one μ (Or.inl rfl), one ν (Or.inr rfl)⟩

/-- **Each nontrivial alternating cycle has opposite strict polarities.**
Consider two stable partial matchings $M,N$ on finite sides with common strict preferences,
and choose an A participant whose partners differ. Throughout that participant's alternating
cycle, either everyone on A favors $M$ and their partners on B favor $N$, or everyone on A
favors $N$ and their partners on B favor $M$. The partner statement applies to both edges
incident to each A participant. No assertion requires different cycles to agree.

Source: A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' draft of 13 December 2016, Exercise 10.2, p. 189, poses the matched-pair comparison.
The cycle dichotomy for all changed partners and both incident edges is derived here. -/
theorem cycle_dichotomy (hμ : IsStableSingle p q μ) (hν : IsStableSingle p q ν) (a : A)
    (changed : μ a ≠ ν a) :
    (∀ x, (alternating hμ hν).SameCycle a x → (p x).lt (μ x) (ν x) ∧
      ∀ b, μ x = some b ∨ ν x = some b → (q b).lt (ν.symm b) (μ.symm b)) ∨
    (∀ x, (alternating hμ hν).SameCycle a x → (p x).lt (ν x) (μ x) ∧
      ∀ b, μ x = some b ∨ ν x = some b → (q b).lt (μ.symm b) (ν.symm b)) := by
  rcases (p a).total changed with pos | neg
  · left; intro x same
    have pref := (sameCycle_prefers_iff hμ hν same).mp pos
    exact ⟨pref, fun _ hb => (edge_prefers_iff hμ hν hb).mp pref⟩
  · right; intro x same
    have rev : (alternating hν hμ).SameCycle a x := by
      change (alternating hμ hν)⁻¹ |>.SameCycle a x
      exact Equiv.Perm.sameCycle_inv.mpr same
    have pref := (sameCycle_prefers_iff hν hμ rev).mp neg
    exact ⟨pref, fun _ hb => (edge_prefers_iff hν hμ hb.symm).mp pref⟩

end MathlibExt.GameTheory.Matching.CyclePolarity

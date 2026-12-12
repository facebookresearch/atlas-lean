/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# Characterization of alternative-based search

A choice process on a type `X` of alternatives records, for every nonempty menu `A ⊆ X` and every
time `t ≥ 1`, the nonempty set `C.choice A t ⊆ A` of alternatives chosen after contemplating `A`
for `t` periods (`ChoiceProcess`). An alternative-based search representation `(u, S)` explains
these choices as the maximizers of a utility `u` over search sets `S A t ⊆ A` that grow with `t`
(`ChoiceProcess.IsABSRepresentation`). Two alternatives chosen from one menu at one time are
related by `ChoiceProcess.ChosenTogether`, and an alternative chosen from a menu at a later time in
place of an earlier choice by `ChoiceProcess.Replaces`. With finitely many alternatives, a choice
process has an alternative-based search representation if and only if these two relations satisfy
only weak cycles (`OnlyWeakCycles`,
`ChoiceProcess.exists_isABSRepresentation_iff_onlyWeakCycles`).

Along a chain of the two relations a representing utility never increases, and it decreases at
each replacement, so a cycle has no replacement. Conversely, with only weak cycles, the number of
alternatives reachable from `x` by steps of the two relations is a utility that is equal on
alternatives chosen together and larger on an alternative that replaces another; the search set
of a menu at time `t` collects the alternatives chosen from it up to time `t`.

## References

* A. Caplin and M. Dean, *Search, choice, and revealed preference*, Theoretical Economics 6 (2011),
  19–48: Definitions 1–3, Lemma 1 and Theorem 1 (pp. 23–25).
-/

@[expose] public section

namespace MathlibExt.Economics.Preference.AlternativeBasedSearch

/-- **Choice process.** A choice process $C$ on a type $X$ of alternatives assigns to each
nonempty menu $A \subseteq X$ and each time $t \ge 1$ a nonempty set $C_A(t) \subseteq A$, the
alternatives chosen after contemplating $A$ for $t$ periods.

Source: introduced here, for the choice processes of A. Caplin and M. Dean, *Search, choice, and
revealed preference*, Theoretical Economics 6 (2011), 19–48, Definition 1 (p. 23), which are
stated there for a nonempty finite set of alternatives.
-/
structure ChoiceProcess (X : Type*) where
  /-- The set chosen from the nonempty menu `A` at time `t`. -/
  choice : {A : Set X // A.Nonempty} → ℕ+ → Set X
  /-- Only alternatives on the menu are chosen. -/
  choice_subset : ∀ A t, choice A t ⊆ A.1
  /-- Some alternative is chosen at every time. -/
  choice_nonempty : ∀ A t, (choice A t).Nonempty

namespace ChoiceProcess

variable {X : Type*}

/-- **Alternative-based search representation.** For a choice process $C$ on $X$, a pair $(u, S)$
of a utility $u : X \to \mathbb{R}$ and, for each nonempty menu $A$, a sequence of nonempty sets
$S_A(t) \subseteq A$ for $t \ge 1$ with $S_A(t) \subseteq S_A(t + 1)$, is an alternative-based
search representation of $C$ if $C_A(t)$ is the set of maximizers of $u$ on $S_A(t)$ for every
nonempty menu $A$ and every time $t \ge 1$.

Source: introduced here, for the alternative-based search representations of A. Caplin and
M. Dean, *Search, choice, and revealed preference*, Theoretical Economics 6 (2011), 19–48,
Definition 2 (p. 23), which are stated there for a nonempty finite set of alternatives.
-/
def IsABSRepresentation (C : ChoiceProcess X) (u : X → ℝ)
    (S : {A : Set X // A.Nonempty} → ℕ+ → Set X) : Prop :=
  (∀ A t, S A t ⊆ A.1 ∧ (S A t).Nonempty) ∧ (∀ A t, S A t ⊆ S A (t + 1)) ∧
    ∀ A t, C.choice A t = {x | x ∈ S A t ∧ ∀ y ∈ S A t, u y ≤ u x}

/-- **Alternatives chosen together.** For a choice process $C$ on $X$, the relation $x \sim y$
holds if $\{x, y\} \subseteq C_A(t)$ for some nonempty menu $A$ and some time $t \ge 1$.

Source: introduced here, for the relation $\sim$ of A. Caplin and M. Dean, *Search, choice, and
revealed preference*, Theoretical Economics 6 (2011), 19–48, Definition 3 (p. 24), which is
stated there for a nonempty finite set of alternatives.
-/
def ChosenTogether (C : ChoiceProcess X) (x y : X) : Prop :=
  ∃ A t, x ∈ C.choice A t ∧ y ∈ C.choice A t

/-- **Replacement in a choice process.** For a choice process $C$ on $X$, the relation
$x \succ_C y$ holds if, for some nonempty menu $A$ and some times $s, t \ge 1$, $y \in C_A(s)$,
$x \in C_A(s + t)$ and $y \notin C_A(s + t)$.

Source: introduced here, for the relation $\succ_C$ of A. Caplin and M. Dean, *Search, choice, and
revealed preference*, Theoretical Economics 6 (2011), 19–48, Definition 3 (pp. 24–25), which is
stated there for a nonempty finite set of alternatives.
-/
def Replaces (C : ChoiceProcess X) (x y : X) : Prop :=
  ∃ A s t, y ∈ C.choice A s ∧ x ∈ C.choice A (s + t) ∧ y ∉ C.choice A (s + t)

end ChoiceProcess

/-- **Only weak cycles.** Relations $P$ and $I$ on $X$ satisfy only weak cycles if every chain
$x_1, \dots, x_n$ with $x_1 = x_n$ and $x_k \mathrel{(P \cup I)} x_{k+1}$ for all $k < n$ has no
$k$ with $x_k \mathrel{P} x_{k+1}$.

Source: introduced here, for the only-weak-cycles condition of A. Caplin and M. Dean, *Search,
choice, and revealed preference*, Theoretical Economics 6 (2011), 19–48, Lemma 1 (p. 25), which
is stated there for a symmetric relation $I$ on a finite set.
-/
def OnlyWeakCycles {X : Type*} (P I : X → X → Prop) : Prop :=
  ∀ (x : X) (l : List X), (x :: l).getLast (List.cons_ne_nil x l) = x →
    List.IsChain (fun a b => P a b ∨ I a b) (x :: l) → List.IsChain (fun a b => ¬ P a b) (x :: l)

section Utility

variable {X : Type*} {P I : X → X → Prop}

-- A function that does not increase along each step of a chain does not increase from the head
-- of the chain to its last element.
private theorem getLast_le_head_of_isChain (f : X → ℝ) {R : X → X → Prop}
    (hR : ∀ a b, R a b → f b ≤ f a) :
    ∀ (a : X) (l : List X), List.IsChain R (a :: l) →
      f ((a :: l).getLast (List.cons_ne_nil a l)) ≤ f a
  | _, [], _ => le_rfl
  | a, b :: l, h => by
    rw [List.isChain_cons_cons] at h
    rw [List.getLast_cons_cons]
    exact (getLast_le_head_of_isChain f hR b l h.2).trans (hR a b h.1)

-- If, moreover, the function decreases along each `P`-step and some step of the chain is a
-- `P`-step, then it decreases from the head of the chain to its last element.
private theorem getLast_lt_head_of_isChain (f : X → ℝ) (hP : ∀ a b, P a b → f b < f a)
    (hI : ∀ a b, I a b → f a = f b) :
    ∀ (a : X) (l : List X), List.IsChain (fun a b => P a b ∨ I a b) (a :: l) →
      ¬ List.IsChain (fun a b => ¬ P a b) (a :: l) →
      f ((a :: l).getLast (List.cons_ne_nil a l)) < f a
  | _, [], _, hn => (hn (List.IsChain.singleton _)).elim
  | a, b :: l, h, hn => by
    have hR : ∀ a b, (P a b ∨ I a b) → f b ≤ f a := fun a b hab =>
      hab.elim (fun h => (hP a b h).le) (fun h => (hI a b h).ge)
    rw [List.isChain_cons_cons] at h hn
    rw [List.getLast_cons_cons]
    by_cases hab : P a b
    · exact (getLast_le_head_of_isChain f hR b l h.2).trans_lt (hP a b hab)
    · exact (getLast_lt_head_of_isChain f hP hI b l h.2 (fun h' => hn ⟨hab, h'⟩)).trans_le
        (hR a b h.1)

-- Relations that a real function respects, strictly on `P` and with equality on `I`, satisfy
-- only weak cycles.
private theorem onlyWeakCycles_of_respects (f : X → ℝ) (hP : ∀ a b, P a b → f b < f a)
    (hI : ∀ a b, I a b → f a = f b) : OnlyWeakCycles P I := by
  intro x l hlast hchain
  by_contra hn
  have h := getLast_lt_head_of_isChain f hP hI x l hchain hn
  rw [hlast] at h
  exact lt_irrefl _ h

-- With finitely many alternatives, relations that satisfy only weak cycles are respected by a
-- real function, strictly on `P` and with equality on `I` if `I` is symmetric: the number of
-- alternatives reachable by steps of `P ∪ I`.
private theorem exists_respects_of_onlyWeakCycles [Finite X] (hI : ∀ a b, I a b → I b a)
    (h : OnlyWeakCycles P I) :
    ∃ f : X → ℝ, (∀ a b, P a b → f b < f a) ∧ (∀ a b, I a b → f a = f b) := by
  let R : X → X → Prop := fun a b => P a b ∨ I a b
  let reach : X → Set X := fun a => {b | Relation.ReflTransGen R a b}
  have hsub : ∀ a b, R a b → reach b ⊆ reach a := fun a b hab c hc =>
    Relation.ReflTransGen.head hab hc
  refine ⟨fun a => ((reach a).ncard : ℝ), fun a b hab => ?_, fun a b hab => ?_⟩
  · have hssub : reach b ⊂ reach a := by
      refine (Set.ssubset_iff_of_subset (hsub a b (Or.inl hab))).2 ⟨a, ?_, ?_⟩
      · exact Relation.ReflTransGen.refl
      · intro hba
        obtain ⟨l, hl, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hba
        have hcyc := h a (b :: l) (by rw [List.getLast_cons_cons]; exact hlast)
          (List.isChain_cons_cons.2 ⟨Or.inl hab, hl⟩)
        exact (List.isChain_cons_cons.1 hcyc).1 hab
    beta_reduce
    exact_mod_cast Set.ncard_lt_ncard hssub
  · have heq : reach a = reach b := (hsub a b (Or.inr hab)).antisymm'
      (hsub b a (Or.inr (hI a b hab)))
    beta_reduce
    rw [heq]

end Utility

namespace ChoiceProcess

variable {X : Type*} (C : ChoiceProcess X)

-- Alternatives chosen together are related in both orders.
private theorem chosenTogether_symm {x y : X} (h : C.ChosenTogether x y) : C.ChosenTogether y x :=
  let ⟨A, t, hx, hy⟩ := h
  ⟨A, t, hy, hx⟩

-- The search sets of a representation grow with time.
private theorem search_mono {u : X → ℝ} {S : {A : Set X // A.Nonempty} → ℕ+ → Set X}
    (h : C.IsABSRepresentation u S) (A : {A : Set X // A.Nonempty}) (s t : ℕ+) :
    S A s ⊆ S A (s + t) := by
  refine PNat.recOn t (h.2.1 A s) (fun n ih => ?_)
  rw [← add_assoc]
  exact ih.trans (h.2.1 A (s + n))

-- A representing utility is equal on alternatives chosen together.
private theorem utility_eq_of_chosenTogether {u : X → ℝ}
    {S : {A : Set X // A.Nonempty} → ℕ+ → Set X} (h : C.IsABSRepresentation u S) {x y : X}
    (hxy : C.ChosenTogether x y) : u x = u y := by
  obtain ⟨A, t, hx, hy⟩ := hxy
  rw [h.2.2 A t] at hx hy
  exact le_antisymm (hy.2 x hx.1) (hx.2 y hy.1)

-- A representing utility is larger on an alternative that replaces another.
private theorem utility_lt_of_replaces {u : X → ℝ} {S : {A : Set X // A.Nonempty} → ℕ+ → Set X}
    (h : C.IsABSRepresentation u S) {x y : X} (hxy : C.Replaces x y) : u y < u x := by
  obtain ⟨A, s, t, hy, hx, hny⟩ := hxy
  rw [h.2.2 A s] at hy
  have hyS : y ∈ S A (s + t) := search_mono C h A s t hy.1
  rw [h.2.2 A (s + t)] at hx hny
  have hny' : ¬ (y ∈ S A (s + t) ∧ ∀ z ∈ S A (s + t), u z ≤ u y) := hny
  push Not at hny'
  obtain ⟨z, hz, hlt⟩ := hny' hyS
  exact hlt.trans_le (hx.2 z hz)

-- The alternatives chosen from a menu up to a given time.
private def chosenUpTo (A : {A : Set X // A.Nonempty}) (t : ℕ+) : Set X :=
  {x | ∃ s ≤ t, x ∈ C.choice A s}

-- A real function that is equal on alternatives chosen together and larger on an alternative
-- that replaces another, with the alternatives chosen up to each time as search sets, is an
-- alternative-based search representation.
private theorem isABSRepresentation_chosenUpTo (v : X → ℝ)
    (hP : ∀ a b, C.Replaces a b → v b < v a) (hI : ∀ a b, C.ChosenTogether a b → v a = v b) :
    C.IsABSRepresentation v C.chosenUpTo := by
  refine ⟨fun A t => ⟨?_, ?_⟩,
    fun A t x ⟨s, hs, hx⟩ => ⟨s, hs.trans (PNat.lt_add_right t 1).le, hx⟩,
    fun A t => Set.ext fun x => ⟨fun hx => ⟨⟨t, le_rfl, hx⟩, ?_⟩, fun ⟨⟨s, hs, hx⟩, hmax⟩ => ?_⟩⟩
  · rintro x ⟨s, -, hx⟩
    exact C.choice_subset A s hx
  · obtain ⟨x, hx⟩ := C.choice_nonempty A t
    exact ⟨x, t, le_rfl, hx⟩
  · rintro y ⟨s, hs, hy⟩
    by_cases hyt : y ∈ C.choice A t
    · exact (hI x y ⟨A, t, hx, hyt⟩).ge
    · have hst : s < t := lt_of_le_of_ne hs (fun h => hyt (h ▸ hy))
      refine (hP x y ⟨A, s, t - s, hy, ?_, ?_⟩).le
      · rwa [PNat.add_sub_of_lt hst]
      · rwa [PNat.add_sub_of_lt hst]
  · by_contra hxt
    have hst : s < t := lt_of_le_of_ne hs (fun h => hxt (h ▸ hx))
    obtain ⟨z, hz⟩ := C.choice_nonempty A t
    have hzx : v x < v z := hP z x ⟨A, s, t - s, hx, by rwa [PNat.add_sub_of_lt hst],
      by rwa [PNat.add_sub_of_lt hst]⟩
    exact absurd (hmax z ⟨t, le_rfl, hz⟩) (not_le.2 hzx)

/-- **Characterization of alternative-based search.** A choice process $C$ on a nonempty finite set
$X$ of alternatives has an alternative-based search representation if and only if the relations
$\succ_C$ and $\sim$ satisfy only weak cycles. The hypothesis that $X$ is nonempty is not used:
with no alternatives, both sides hold. It is kept because the source states it.

Source: A. Caplin and M. Dean, *Search, choice, and revealed preference*, Theoretical Economics 6
(2011), 19–48, Theorem 1 (p. 25).
-/
theorem exists_isABSRepresentation_iff_onlyWeakCycles [Finite X] [_hX : Nonempty X] :
    (∃ u S, C.IsABSRepresentation u S) ↔ OnlyWeakCycles C.Replaces C.ChosenTogether := by
  constructor
  · rintro ⟨u, S, h⟩
    exact onlyWeakCycles_of_respects u (fun a b hab => utility_lt_of_replaces C h hab)
      (fun a b hab => utility_eq_of_chosenTogether C h hab)
  · intro h
    obtain ⟨v, hP, hI⟩ := exists_respects_of_onlyWeakCycles
      (fun a b hab => chosenTogether_symm C hab) h
    exact ⟨v, C.chosenUpTo, isABSRepresentation_chosenUpTo C v hP hI⟩

end ChoiceProcess

end MathlibExt.Economics.Preference.AlternativeBasedSearch

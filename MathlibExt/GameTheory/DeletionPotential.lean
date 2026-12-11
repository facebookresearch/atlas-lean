/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.PotentialGame
import Mathlib.Tactic

/-!
# Exact payoff potentials on profiles with one player absent

The missing label is retained but its action is not. Extending a fixed potential down one
population level does not supply compatible utilities at any other level.

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of 13 December 2016, §4.4.1, equations (4.8)–(4.10) and Remark 4.4.5, p. 87;
Exercise 4.19, p. 97, asks to extend an exact potential by one deletion. Uniqueness and the
compatibility test for prescribed utilities at all population sizes are proved here.
-/

@[expose] public section

namespace MathlibExt.GameTheory.DeletionPotential

open PotentialGame

variable {I : Type*} {S : I → Type*}

/-- **Action profile with a specified player absent.**
For player labels $I$ and action types $S_j$ that may depend on the player, deleting $i$ leaves
an action in $S_j$ for each label $j\ne i$. A single-player game therefore has one empty
opponent profile; with no players there is no label to delete.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §4.4.1, p. 87, uses the opponents' profile in (4.8)–(4.10), and Exercise
4.19, p. 97, asks for the one-player deletion extension. This indexed type represents it. -/
abbrev Without (S : I → Type*) (i : I) := (j : {j : I // j ≠ i}) → S j.val

/-- **Restriction of a complete action profile upon deleting one label.**
From a profile $s$ assigning each player $j$ an action of type $S_j$, omit label $i$ and keep
every other player's action with its original label. No reference action is assigned to $i$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §4.4.1, p. 87, writes the opponents' profile in the deletion rule (4.10).
Exercise 4.19, p. 97, asks for an extension to these profiles. Restriction is defined here. -/
def omitPlayer (s : ∀ j, S j) (i : I) : Without S i := fun j => s j.val

variable [DecidableEq I]

private def fill (i : I) (r : Without S i) (a : S i) (j : I) : S j :=
  if h : j = i then h.symm ▸ a else r ⟨j, h⟩

private theorem omit_fill (i : I) (r : Without S i) (a : S i) :
    omitPlayer (fill i r a) i = r := by
  funext j; simp [omitPlayer, fill, j.property]

private theorem fill_omit (s : ∀ j, S j) (i : I) (a : S i) :
    fill i (omitPlayer s i) a = Function.update s i a := by
  funext j; by_cases h : j = i
  · subst j; simp [fill]
  · simp [fill, h, omitPlayer]

private theorem omit_update (s : ∀ j, S j) (i : I) (a : S i) :
    omitPlayer (Function.update s i a) i = omitPlayer s i := by
  rw [← fill_omit, omit_fill]

/-- **One-deletion extension of a fixed potential.**
Fix a function $\Phi$ on complete profiles in a game with player-dependent actions and real
utilities $u_i$. A family $D_i$ on the profiles omitting player $i$ satisfies the deletion
rule when $\Phi(s)=D_i(s_{-i})+u_i(s)$ for each complete profile $s$ and each player $i$.
Only the full population and the populations missing one specified player enter this rule.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Remark 4.4.5, p. 87, states the marginal identity (4.10); Exercise 4.19,
p. 97, asks to extend a given potential in this sense. This definition encodes that identity. -/
def ExtendsByDeletion (u : I → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ)
    (D : (i : I) → Without S i → ℝ) : Prop :=
  ∀ s i, Φ s = D i (omitPlayer s i) + u i s

/-- **Exact potential if and only if a one-deletion extension exists.**
For real utilities $u_i$, player-dependent action types $S_i$, and a fixed full-profile
function $\Phi$, exactness means every unilateral utility change equals the potential change.
This is equivalent to the existence of functions $D_i$ on the actual opponent profiles with
$\Phi(s)=D_i(s_{-i})+u_i(s)$. Finiteness is unnecessary. Even an empty action type is allowed:
there is no constraint from a missing-player profile that has no full completion.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, §4.4.1, p. 87, gives (4.9) and Remark 4.4.5 states both implications for
finite games, assigning the extension direction as Exercise 4.19, p. 97. The equivalence
for dependent actions, with the stated empty-type convention, is proved here. -/
theorem exact_iff_extension (u : I → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ) :
    IsExactPotential u Φ ↔ ∃ D, ExtendsByDeletion u Φ D := by
  classical
  constructor
  · intro hp
    let D (i : I) (r : Without S i) := if h : Nonempty (S i) then
      Φ (fill i r h.some) - u i (fill i r h.some) else 0
    refine ⟨D, fun s i => ?_⟩
    have hi : Nonempty (S i) := ⟨s i⟩
    simp only [D, dite_eq_left hi, fill_omit]
    linarith only [hp s i hi.some]
  · rintro ⟨D, hd⟩ s i a
    have h := hd (Function.update s i a) i; rw [omit_update] at h
    linarith only [h, hd s i]

/-- **Sharp completion criterion for uniqueness with empty action types.**
Fix utilities and a function on full profiles for player-dependent action types. Exactly one
deleted-player extension obeys the marginal identity if and only if the function is exact and
every opponent profile can be completed by the omitted player. An absent action type can leave
an existing opponent profile unconstrained, but if that opponent-profile type is itself empty
there is no value to specify. The statement also covers an empty player set.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.19, p. 97, asks for existence of the deletion extension in the
finite-game setting of (4.10), p. 87. The precise uniqueness criterion including action types
with no members is an additional result proved here. -/
theorem unique_extension_iff (u : I → (∀ j, S j) → ℝ) (Φ : (∀ j, S j) → ℝ) :
    (∃! D, ExtendsByDeletion u Φ D) ↔
      IsExactPotential u Φ ∧ ∀ i : I, Nonempty (Without S i) → Nonempty (S i) := by
  constructor
  · rintro ⟨D, hd, hu⟩; refine ⟨(exact_iff_extension u Φ).mpr ⟨D, hd⟩, ?_⟩
    rintro i ⟨r⟩; by_contra he
    let E (j : I) (t : Without S j) := D j t + 1
    have hE : ExtendsByDeletion u Φ E := fun s _ => (he ⟨s i⟩).elim
    have eq := congrFun (congrFun (hu E hE) i) r
    change D i r + 1 = D i r at eq; linarith
  · rintro ⟨h, complete⟩; obtain ⟨D, hd⟩ := (exact_iff_extension u Φ).mp h
    refine ⟨D, hd, fun E he => ?_⟩; funext i r
    obtain ⟨a⟩ := complete i ⟨r⟩
    have h₁ := hd (fill i r a) i; have h₂ := he (fill i r a) i
    rw [omit_fill] at h₁ h₂; linarith

/-- **The one-deletion extension is unique when every omitted action can be filled.**
Let every player $i$ have a nonempty action type $S_i$. For fixed real utilities and fixed
full-profile potential $\Phi$, exactness is equivalent to the existence of exactly one family
$D_i$ on profiles omitting $i$ such that $\Phi(s)=D_i(s_{-i})+u_i(s)$. In particular the
value on an opponent profile is $\Phi(s)-u_i(s)$ for any completion $s$. The original
potential is held fixed, so there is no freedom to add a constant to its extension.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Exercise 4.19, p. 97, requests existence in the setting of (4.9)–(4.10),
p. 87. Uniqueness on the actual omitted-player profiles and its equivalence with exactness
under the stated nonemptiness hypothesis are proved here. -/
theorem exact_iff_unique_extension [∀ i, Nonempty (S i)] (u : I → (∀ j, S j) → ℝ)
    (Φ : (∀ j, S j) → ℝ) : IsExactPotential u Φ ↔ ∃! D, ExtendsByDeletion u Φ D := by
  rw [unique_extension_iff]; exact ⟨fun h => ⟨h, fun _ _ => inferInstance⟩, And.left⟩

/-- **Utility collected on joining a finite population.**
Suppose every finite set $C$ of players has its own utility table on the partial action profiles
of just its members. Fix an action assignment $s$. When $i$ joins the current set $B$, the
entry charge is the utility of $i$ in $B\cup\{i\}$ at the restriction of $s$ to that set. In an
actual entry $i$ is not already in $B$. No utility table is inferred from a larger game.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Remark 4.4.5, p. 87, suggests accumulating utilities as players join;
Exercise 4.19, p. 97, asks only about one deletion. This population-indexed input and charge
are defined here to formulate an additional compatibility question. -/
def entryCharge (u : (C : Finset I) → ((j : C) → S j.val) → C → ℝ) (s : ∀ j, S j)
    (B : Finset I) (i : I) : ℝ :=
  u (insert i B) (fun j => s j.val) ⟨i, Finset.mem_insert_self ..⟩

/-- **Accumulated utility along an entry order.**
Fix player-dependent actions $s_i$ and a real utility table for each finite participating set,
depending only on its members' actions. An entry list is written with its latest arrival first.
Its total is zero for the empty list; otherwise add the last entrant's utility in the resulting
population to the total for the earlier list. Only lists of distinct labels represent entries.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Remark 4.4.5, p. 87, suggests summing entrants' utilities. Exercise 4.19,
p. 97, asks only for a one-deletion extension. The list convention and recursive sum for
separately supplied population utilities are defined here. -/
def entryTotal (u : (C : Finset I) → ((j : C) → S j.val) → C → ℝ) (s : ∀ j, S j) : List I → ℝ
  | [] => 0
  | i :: l => entryTotal u s l + entryCharge u s l.toFinset i

private abbrev Squares (f : Finset I → I → ℝ) := ∀ (B : Finset I) (i j : I),
  i ∉ B → j ∉ B → i ≠ j → f B i + f (insert i B) j = f B j + f (insert j B) i

private theorem sets_eq {l r : List I} (h : l.Perm r) : l.toFinset = r.toFinset := by
  ext i; simpa only [List.mem_toFinset] using (h.mem_iff (a := i))

variable (u : (C : Finset I) → ((j : C) → S j.val) → C → ℝ) (s : ∀ j, S j)

private theorem reorder (hs : Squares (entryCharge u s)) {l r : List I} (h : l.Perm r)
    (hd : l.Nodup) : entryTotal u s l = entryTotal u s r := by
  induction h with
  | nil => rfl
  | cons i perm ih => simp only [entryTotal, sets_eq perm, ih (List.nodup_cons.mp hd).2]
  | swap i j l =>
    have hj := (List.nodup_cons.mp hd).1
    have hi := (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1
    have h₁ : j ≠ i ∧ j ∉ l := by simpa using hj
    have eq := hs l.toFinset i j (by simpa using hi) (by simpa using h₁.2) (Ne.symm h₁.1)
    simp only [entryTotal, List.toFinset_cons]; linarith only [eq]
  | trans ab _ hab hbc => exact (hab hd).trans (hbc (ab.nodup_iff.mp hd))

/-- **Order-independent entry is equivalent to the two-entrant compatibility test.**
Suppose tables of real utilities are given for every finite participating set, on the actions
of its members alone. Fix an action for each player. Write $c(B,i)$ for the utility of new
entrant $i$ in $B\cup\{i\}$. Entry totals agree for any reordering of distinct entrants exactly
when, from every finite base $B$, any two different new labels $i,j$ give the same sum in
either order: $c(B,i)+c(B\cup\{i\},j)=c(B,j)+c(B\cup\{j\},i)$. The player set need not be finite.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Remark 4.4.5, p. 87, suggests adding players successively. Exercise 4.19,
p. 97, concerns only one deletion from a fixed game. This necessary and sufficient compatibility
test for separately specified utilities at all population sizes is proved here. -/
theorem entry_order_iff :
    (∀ l r : List I, l.Nodup → l.Perm r → entryTotal u s l = entryTotal u s r) ↔
    ∀ (B : Finset I) (i j : I), i ∉ B → j ∉ B → i ≠ j →
      entryCharge u s B i + entryCharge u s (insert i B) j =
        entryCharge u s B j + entryCharge u s (insert j B) i := by
  refine ⟨fun h B i j hi hj hij => ?_, fun hs _ _ hd perm => reorder u s hs perm hd⟩
  have hd : (j :: i :: B.toList).Nodup := by simp [hi, hj, Ne.symm hij, B.nodup_toList]
  have eq := h _ _ hd (List.Perm.swap i j B.toList)
  simp only [entryTotal, List.toFinset_cons, Finset.toList_toFinset] at eq; linarith only [eq]

/-- **Unique normalized entry potential on finite participating sets.**
For fixed player actions and real utilities specified on every finite population's actual
profiles, let $c(B,i)$ be the utility of $i$ just after joining $B$. There is exactly one
set function $V$ with $V(\varnothing)=0$ and $V(B\cup\{i\})=V(B)+c(B,i)$ for every new
entrant if and only if total utility collected from entrants is independent of the order in
which distinct labels join. The normalization pins down the otherwise free additive constant.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
13 December 2016, Remark 4.4.5, p. 87, gives the one-deletion formula and suggests adding
players in sequence. Exercise 4.19, p. 97, asks for existence at the level just below the full
game. The normalized reconstruction on all finite participating sets is proved here. -/
theorem unique_population_iff_order :
    (∃! V : Finset I → ℝ, V ∅ = 0 ∧
      ∀ (B : Finset I) (i : I), i ∉ B → V (insert i B) = V B + entryCharge u s B i) ↔
    ∀ l r : List I, l.Nodup → l.Perm r → entryTotal u s l = entryTotal u s r := by
  have telescope (V : Finset I → ℝ) (hz : V ∅ = 0)
      (h : ∀ B i, i ∉ B → V (insert i B) = V B + entryCharge u s B i) (l : List I)
      (hd : l.Nodup) : V l.toFinset = entryTotal u s l := by
    induction l with
    | nil => exact hz
    | cons i l ih =>
      obtain ⟨hne, hl⟩ := List.nodup_cons.mp hd
      rw [entryTotal, List.toFinset_cons, h _ _ (by simpa using hne), ih hl]
  constructor
  · rintro ⟨V, ⟨hz, hv⟩, _⟩ l r hd h
    rw [← telescope V hz hv l hd, ← telescope V hz hv r (h.nodup_iff.mp hd), sets_eq h]
  · intro ord
    let V (B : Finset I) := entryTotal u s B.toList
    refine ⟨V, ⟨by simp [V, entryTotal], fun B i hi => ?_⟩, ?_⟩
    · have perm : (insert i B).toList.Perm (i :: B.toList) := by
        apply List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _)
          (by simp [hi, B.nodup_toList]); simp
      simpa [V, entryTotal] using ord _ _ (Finset.nodup_toList _) perm
    · rintro W ⟨hz, hw⟩; funext B
      simpa [V] using telescope W hz hw B.toList B.nodup_toList

end MathlibExt.GameTheory.DeletionPotential

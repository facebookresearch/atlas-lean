/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Logic.Function.Basic
import Mathlib.Tactic

/-!
# Hidden directory axes from uncolored collisions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan uses equality of hash addresses to describe
collisions. The two-directory grid representation and its rigidity are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AnonymousTwinDirectoryAxes

/-- **A pair collides if either of two anonymous address maps agrees.** Only one
Boolean report per pair is used: neither the address names, the contributing
directory, nor the number of matching addresses appears in the report.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan detects collisions by equality in a static hash
table. This union of two unlabelled collision relations is defined here. -/
def collides {I J A B : Type*} (p : I → J → A) (q : I → J → B) (i u : I) (j v : J) :=
  p i j=p u v ∨ q i j=q u v

private theorem horizontal {I J A B : Type*} (p : I → J → A) (q : I → J → B)
    (r s : I) (a b : J) (rs : r ≠ s) (ab : a ≠ b)
    (tab : ∀ i u j v, collides p q i u j v ↔ i = u ∨ j = v) (edge : p r a = p r b) :
    ∃ f : I → A,∃ g : J → B,Function.Injective f ∧ Function.Injective g ∧
      ∀ i j,p i j=f i ∧ q i j=g j := by
  have diag i u j v (iu : i≠u) (jv : j≠v) : p i j≠p u v ∧ q i j≠q u v := by
    have no := fun e ↦ ((tab i u j v).mp e).elim iu jv
    exact ⟨fun e ↦ no (.inl e),fun e ↦ no (.inr e)⟩
  have lines i (ne : i≠r) : q i a=q r a ∧ q i b=q r b := by
    have l := (tab i r a a).mpr (.inr rfl); have h := (tab i r b b).mpr (.inr rfl)
    exact ⟨l.resolve_left (fun e ↦ (diag i r a b ne ab).1 (e.trans edge)),
      h.resolve_left (fun e ↦ (diag i r b a ne (Ne.symm ab)).1 (e.trans edge.symm))⟩
  have sep : q r a≠q r b := fun e ↦ (diag s r a b (Ne.symm rs) ab).2
    ((lines s (Ne.symm rs)).1.trans e)
  have line i : p i a=p i b ∧ q i a≠q i b := by
    by_cases h : i=r
    · subst i; exact ⟨edge,sep⟩
    · obtain ⟨l,g⟩ := lines i h; have qne : q i a≠q i b := by rwa [l,g]
      exact ⟨((tab i i a b).mpr (.inl rfl)).resolve_right qne,qne⟩
  have axis i j : p i j=p i a := by
    by_contra ne
    have l := ((tab i i j a).mpr (.inl rfl)).resolve_left ne
    have h := ((tab i i j b).mpr (.inl rfl)).resolve_left (fun e ↦ ne (e.trans (line i).1.symm))
    exact (line i).2 (l.symm.trans h)
  have inj : Function.Injective (fun i ↦ p i a) := by
    intro i u e; by_contra ne; exact (diag i u a b ne ab).1 (e.trans (axis u b).symm)
  have other i j : q i j=q r j := by
    by_cases h : i=r
    · rw [h]
    · exact ((tab i r j j).mpr (.inr rfl)).resolve_left
        (fun e ↦ h (inj ((axis i j).symm.trans (e.trans (axis r j)))))
  refine ⟨fun i ↦ p i a,fun j ↦ q r j,inj,?_,fun i j ↦ ⟨axis i j,other i j⟩⟩
  intro j v e; by_contra ne; exact (diag r s j v rs ne).2 (e.trans (other s v).symm)

/-- **A full grid of anonymous collision reports determines both address axes.**
Assume each axis has at least two keys. The reported collision relation is exactly
row-or-column agreement if and only if the maps factor as independent injections
of the row and column, in either order. There are no independent row-by-row swaps
or identifications of distinct occupied addresses on an axis. Unused addresses are
unconstrained; in particular neither map is required to exhaust its codomain.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static address hashing, p. 67. Vadhan uses static address collisions. The uncoloured
two-directory grid rigidity statement is derived here. -/
theorem axes {I J A B : Type*} (p : I → J → A) (q : I → J → B) (r s : I) (a b : J)
    (rs : r ≠ s) (ab : a ≠ b) :
    (∀ i u j v,collides p q i u j v ↔ i=u ∨ j=v) ↔
      (∃ f : I → A,∃ g : J → B,Function.Injective f ∧ Function.Injective g ∧
        ∀ i j,p i j=f i ∧ q i j=g j) ∨
      (∃ f : I → B,∃ g : J → A,Function.Injective f ∧ Function.Injective g ∧
        ∀ i j,q i j=f i ∧ p i j=g j) := by
  constructor
  · intro h; rcases (h r r a b).mpr (.inl rfl) with e|e
    · exact .inl (horizontal p q r s a b rs ab h e)
    · exact .inr (horizontal q p r s a b rs ab (fun i u j v ↦ or_comm.trans (h i u j v)) e)
  · rintro (⟨f,g,F,G,t⟩|⟨f,g,F,G,t⟩) i u j v
    · simp only [collides,(t i j).1,(t i j).2,(t u v).1,(t u v).2,F.eq_iff,G.eq_iff]
    · simp only [collides,(t i j).1,(t i j).2,(t u v).1,(t u v).2,F.eq_iff,G.eq_iff,or_comm]

end MathlibExt.Combinatorics.AnonymousTwinDirectoryAxes

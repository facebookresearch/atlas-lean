/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.CompleteLattice.Defs

/-!
# Implicative structures

An implicative structure equips a complete lattice with an implication antitone in its first
argument and preserving arbitrary meets in its second argument. Application in a fixed second
argument is left adjoint to implication with that argument fixed on the left.

The application results are promoted from this repository's FormalizedPapers formalization
`FormalizedPapers.Logic.Miquel2020.ImplicativeAlgebras.Main` of Alexandre Miquel,
*Implicative algebras: a new foundation for realizability and forcing*, arXiv:1802.00528v4,
Definitions 2.1 and 2.11 and Proposition 2.12.
-/

@[expose] public section

/-- A complete lattice equipped with an implication that is antitone in its first argument and
preserves all meets in its second argument. Preservation of meets implies monotonicity in the
second argument. -/
@[ext]
structure ImplicativeStructure (α : Type*) [CompleteLattice α] where
  /-- Implication. -/
  imp : α → α → α
  /-- Implication is antitone in its first argument. -/
  imp_antitone (c : α) : Antitone (fun b => imp b c)
  /-- Implication in its second argument preserves arbitrary meets, including the empty meet. -/
  imp_sInf (b : α) (s : Set α) : imp b (sInf s) = sInf (imp b '' s)

namespace ImplicativeStructure

/-- Application takes the infimum of the elements `c` satisfying `a ≤ A.imp b c`. -/
def app {α : Type*} [CompleteLattice α] (A : ImplicativeStructure α) (a b : α) : α :=
  sInf {c : α | a ≤ A.imp b c}

private theorem monotone_imp {α : Type*} [CompleteLattice α] (A : ImplicativeStructure α)
    (b : α) : Monotone (A.imp b) := by
  intro c d hcd
  let s : Set α := {x | x = c ∨ x = d}
  have hs : sInf s = c :=
    le_antisymm (sInf_le (s := s) (Or.inl rfl))
      (le_sInf fun _ hx => hx.elim (fun h => h ▸ le_rfl) (fun h => h ▸ hcd))
  calc
    A.imp b c = sInf (A.imp b '' s) := by rw [← hs, A.imp_sInf]
    _ ≤ A.imp b d := sInf_le (Set.mem_image_of_mem _ (show d ∈ s from Or.inr rfl))

/-- Application in the first argument is left adjoint to implication in the second argument. -/
theorem gc_app_imp {α : Type*} [CompleteLattice α] (A : ImplicativeStructure α)
    (b : α) : GaloisConnection (A.app · b) (A.imp b) := by
  intro a c
  refine ⟨?_, fun h => sInf_le (s := {d : α | a ≤ A.imp b d}) h⟩
  intro h
  have ha : a ≤ A.imp b (A.app a b) := by
    rw [app, A.imp_sInf]
    refine le_sInf ?_
    rintro _ ⟨d, hd, rfl⟩
    exact hd
  exact ha.trans (A.monotone_imp b h)

/-- Implication reverses the order in its first argument and preserves it in its second. -/
theorem imp_mono {α : Type*} [CompleteLattice α] (A : ImplicativeStructure α)
    {a a' b b' : α} (ha : a' ≤ a) (hb : b ≤ b') :
    A.imp a b ≤ A.imp a' b' :=
  (A.monotone_imp a hb).trans (A.imp_antitone b' ha)

/-- Comparison with an application is equivalent to comparison with the corresponding implication. -/
theorem app_le_iff_le_imp {α : Type*} [CompleteLattice α] (A : ImplicativeStructure α)
    {a b c : α} : A.app a b ≤ c ↔ a ≤ A.imp b c :=
  A.gc_app_imp b a c

/-- An element lies below the implication from an argument to its application at that argument. -/
theorem le_imp_app {α : Type*} [CompleteLattice α] (A : ImplicativeStructure α)
    (a b : α) : a ≤ A.imp b (A.app a b) :=
  A.app_le_iff_le_imp.mp le_rfl

/-- Application is monotone in both arguments. -/
theorem app_mono {α : Type*} [CompleteLattice α] (A : ImplicativeStructure α)
    {a a' b b' : α} (ha : a ≤ a') (hb : b ≤ b') :
    A.app a b ≤ A.app a' b' :=
  (A.gc_app_imp b).l_le <|
    ha.trans ((A.le_imp_app a' b').trans (A.imp_antitone _ hb))

/-- Applying an implication to its antecedent gives a lower bound for its consequent. -/
theorem app_imp_le {α : Type*} [CompleteLattice α] (A : ImplicativeStructure α)
    (a b : α) : A.app (A.imp a b) a ≤ b :=
  (A.gc_app_imp a).l_u_le b

/-- Application is the least element whose implication from the argument lies above the input. -/
theorem isLeast_app {α : Type*} [CompleteLattice α] (A : ImplicativeStructure α)
    (a b : α) : IsLeast {c : α | a ≤ A.imp b c} (A.app a b) :=
  ⟨A.le_imp_app a b, fun _ hc => A.app_le_iff_le_imp.mpr hc⟩

end ImplicativeStructure

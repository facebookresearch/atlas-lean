/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.CTLStarSimulation

/-!
# CTL* preservation regression tests

The two-state chain enters an absorbing `p` state. The bisimilar split system has two
copies of that state. The larger system also allows a loop at the root, where `p` is false.

- No label-respecting bisimulation relates the chain root to the loop root: the release formula
  distinguishes them.
-/

namespace Cslib.CTLStar.Tests

private def chain : LTS Bool Unit where
  Tr _ _ t := t = true

private def split : LTS (Option Bool) Unit where
  Tr s _ t := match s, t with
    | none, some _ => True
    | some b, some c => b = c
    | _, _ => False

private def loop : LTS (Option Bool) Unit where
  Tr s a t := split.Tr s a t ∨ (s = none ∧ t = none)

private def p (s : Bool) (_ : Unit) : Prop := s = true

private def q (t : Option Bool) (_ : Unit) : Prop := t.isSome = true

private def rel (s : Bool) (t : Option Bool) : Prop := s = t.isSome

private theorem same_atoms ⦃s t⦄ (h : rel s t) (a : Unit) : p s a ↔ q t a := by
  change s = t.isSome at h
  simp only [p, q, h]

private theorem serial_chain : CTL.Serial chain :=
  CTL.serial_of_unit_step fun _ => ⟨true, rfl⟩

private theorem serial_split : CTL.Serial split := by
  apply CTL.serial_of_unit_step
  rintro (_ | b)
  · exact ⟨some false, trivial⟩
  · exact ⟨some b, rfl⟩

private theorem serial_loop : CTL.Serial loop := by
  apply CTL.serial_of_unit_step
  rintro (_ | b)
  · exact ⟨none, Or.inr ⟨rfl, rfl⟩⟩
  · exact ⟨some b, Or.inl rfl⟩

private theorem bis : chain.IsBisimulation split rel := by
  intro s t _ a
  cases t with
  | none =>
    constructor
    · intro s' hs'
      exact ⟨some false, trivial, hs'⟩
    · rintro (_ | b) ht
      · exact ht.elim
      · exact ⟨true, rfl, rfl⟩
  | some c =>
    constructor
    · intro s' hs'
      exact ⟨some c, rfl, hs'⟩
    · rintro (_ | b) ht
      · exact ht.elim
      · exact ⟨true, rfl, rfl⟩

private theorem sim : chain.IsSimulation loop rel := by
  intro s t h a s' hs'
  obtain ⟨t', ht', hrel⟩ := bis.follow_fst h hs'
  exact ⟨t', Or.inl ht', hrel⟩

private theorem not_bis : ¬chain.IsBisimulation loop rel := by
  intro h
  have hloop : loop.Tr none () none := Or.inr ⟨rfl, rfl⟩
  obtain ⟨s, hstep, hrel⟩ := h.follow_snd (show rel false none from rfl) hloop
  change s = true at hstep
  change s = false at hrel
  exact Bool.noConfusion (hrel.symm.trans hstep)

private def nestedUntil : StateFormula Unit :=
  .exists (.until (.state (.not (.atom ()))) (.state (.exists (.state (.atom ())))))

-- A one-step run is enough: before the witness the guard is true, and at the witness
-- the inner existential is witnessed by the absorbing state's constant run.
private theorem nested_until_at_root {S : Type} {M : LTS S Unit} {v : S → Unit → Prop}
    {root good : S} (hstep : M.Tr root () good) (hloop : M.Tr good () good)
    (hroot : ¬v root ()) (hgood : v good ()) : StateSat M v nestedUntil root := by
  rw [nestedUntil, stateSat_exists_unit_iff]
  let run : ℕ → S := fun | 0 => root | _ + 1 => good
  refine ⟨run, rfl, ?_, ?_⟩
  · rintro (_ | i)
    · exact hstep
    · exact hloop
  · rw [pathSat_state_until_iff]
    refine ⟨1, ?_, ?_⟩
    · rw [stateSat_exists_unit_iff]
      refine ⟨fun _ => good, rfl, fun _ => hloop, ?_⟩
      rw [pathSat_state, stateSat_atom_iff]
      exact hgood
    · intro j hj
      obtain rfl := Nat.lt_one_iff.mp hj
      exact (stateSat_not_atom_iff _ _).mpr hroot

example : StateSat chain p nestedUntil false ∧ StateSat split q nestedUntil none :=
  ⟨nested_until_at_root rfl rfl Bool.noConfusion rfl,
    nested_until_at_root (good := some true) trivial rfl Bool.noConfusion rfl⟩

-- At an absorbing `p` state the same until formula holds at index zero, even though its
-- left operand is false there.
example : StateSat chain p nestedUntil true := by
  rw [nestedUntil, stateSat_exists_unit_iff]
  refine ⟨fun _ => true, rfl, fun _ => rfl, ?_⟩
  rw [pathSat_state_until_iff]
  refine ⟨0, ?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩
  rw [stateSat_exists_unit_iff]
  refine ⟨fun _ => true, rfl, fun _ => rfl, ?_⟩
  exact (pathSat_state _ _).symm ▸ (stateSat_atom_iff _ _).mpr rfl

private def releaseFormula : StateFormula Unit :=
  .forall ((PathFormula.state (.not (.atom ()))).release (.next (.state (.atom ()))))

-- At the root, the left literal releases the right one after position zero. This formula
-- also holds in the larger system, so the simulation arm can be used at the extra branch.
private def initialRelease : StateFormula Unit :=
  .forall ((PathFormula.state (.not (.atom ()))).release (.state (.not (.atom ()))))

-- For `A (¬p R X p)`, `X p` is required at position zero, when `¬p` first holds.
-- For every later position, that earlier occurrence of `¬p` is a release witness.
private theorem release_at_root {S : Type} {M : LTS S Unit} {v : S → Unit → Prop} {root : S}
    (hroot : ¬v root ()) (hnext : ∀ t, M.Tr root () t → v t ()) :
    StateSat M v releaseFormula root := by
  rw [releaseFormula, stateSat_forall_unit_iff]
  intro run h0 hrun
  rw [pathSat_release_iff]
  intro k
  by_cases hk : k = 0
  · subst k
    left
    rw [Semantics.shiftSeq_zero, pathSat_next, pathSat_state_shift, stateSat_atom_iff]
    exact hnext _ (h0 ▸ hrun 0)
  · right
    refine ⟨0, Nat.pos_of_ne_zero hk, ?_⟩
    rw [pathSat_state_shift, h0, stateSat_not_atom_iff]
    exact hroot

private theorem release_chain : StateSat chain p releaseFormula false :=
  release_at_root Bool.noConfusion fun _ ht => ht

example : StateSat split q releaseFormula none :=
  release_at_root Bool.noConfusion (by
    rintro (_ | b) ht
    · exact ht.elim
    · rfl)

-- Release does not require a releasing event when the right operand holds forever.
example : StateSat chain p releaseFormula true := by
  rw [releaseFormula, stateSat_forall_unit_iff]
  intro run _ hrun
  rw [pathSat_release_iff]
  intro k
  left
  rw [pathSat_next, Semantics.shiftSeq_add, pathSat_state_shift, stateSat_atom_iff]
  exact hrun k

-- The added constant root run falsifies the same formula at position zero. In particular,
-- simulation does not preserve ACTL* from the simulated state to the simulating state.
example : chain.IsSimulation loop rel ∧ ¬chain.IsBisimulation loop rel ∧
    StateSat chain p releaseFormula false ∧ ¬StateSat loop q releaseFormula none := by
  refine ⟨sim, not_bis, release_chain, ?_⟩
  rw [releaseFormula, stateSat_forall_unit_iff]
  intro h
  have bad := h (fun _ => none) rfl fun _ => Or.inr ⟨rfl, rfl⟩
  rcases (pathSat_release_iff _ _ _).mp bad 0 with hn | ⟨j, hj, _⟩
  · rw [Semantics.shiftSeq_zero, pathSat_next, pathSat_state_shift, stateSat_atom_iff] at hn
    exact Bool.noConfusion hn
  · exact (Nat.not_lt_zero j hj).elim

-- Clients use each arm of the compound theorem, with a formula containing `E` in the first.
example : StateSat chain p nestedUntil false ↔ StateSat split q nestedUntil none :=
  (stateSat_bisimulation_and_actlStar_simulation serial_chain serial_split same_atoms
    (show rel false none from rfl)).1 bis nestedUntil

example : StateSat chain p initialRelease false := by
  have hsat : StateSat loop q initialRelease none := by
    rw [initialRelease, stateSat_forall_unit_iff]
    intro run h0 _
    rw [pathSat_release_iff]
    have hzero : PathSat loop q (.state (.not (.atom ()))) (Semantics.shiftSeq run 0) := by
      rw [pathSat_state_shift, h0, stateSat_not_atom_iff]
      exact Bool.noConfusion
    intro k
    cases k with
    | zero => exact Or.inl hzero
    | succ k => exact Or.inr ⟨0, Nat.zero_lt_succ k, hzero⟩
  exact (stateSat_bisimulation_and_actlStar_simulation serial_chain serial_loop same_atoms
    (show rel false none from rfl)).2 sim initialRelease
    (.forall (.release (.state (.notAtom ())) (.state (.notAtom ())))) hsat

/-- The constant root run falsifies the release formula in the loop system. -/
private theorem release_loop_false : ¬StateSat loop q releaseFormula none := by
  rw [releaseFormula, stateSat_forall_unit_iff]
  intro h
  have bad := h (fun _ => none) rfl fun _ => Or.inr ⟨rfl, rfl⟩
  rcases (pathSat_release_iff _ _ _).mp bad 0 with hn | ⟨j, hj, _⟩
  · rw [Semantics.shiftSeq_zero, pathSat_next, pathSat_state_shift, stateSat_atom_iff] at hn
    exact Bool.noConfusion hn
  · exact (Nat.not_lt_zero j hj).elim

/-- No label-respecting bisimulation relates the chain root to the loop root. -/
private theorem not_bisimilar_chain_loop :
    ¬ ∃ R : Bool → Option Bool → Prop, R false none ∧
      (∀ s t, R s t → ∀ a, p s a ↔ q t a) ∧ chain.IsBisimulation loop R := by
  rintro ⟨R, hR, hlabels, hbis⟩
  have hiff := (stateSat_bisimulation_and_actlStar_simulation serial_chain serial_loop
    hlabels hR).1 hbis releaseFormula
  exact release_loop_false (hiff.mp release_chain)

/-- The release formula distinguishes the chain root from the loop root. -/
private theorem distinguishing_releaseFormula :
    StateSat chain p releaseFormula false ∧ ¬StateSat loop q releaseFormula none :=
  ⟨release_chain, release_loop_false⟩

#print axioms not_bisimilar_chain_loop
#print axioms distinguishing_releaseFormula

end Cslib.CTLStar.Tests

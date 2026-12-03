/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.AbstractInterpretation
import CSLibExt.Languages.StaticAnalysis.OctagonDomain
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace Cslib.StaticAnalysis

private def directedBound (c : ℤ) : Matrix (Fin 2) (Fin 2) (WithTop ℤ) :=
  fun i j => if i = 0 ∧ j = 1 then (↑c : WithTop ℤ) else ⊤

-- The finite entry gives the directed edge 0 → 1 of weight 3, not its reverse or weight 4.
example : (∃ e, (potentialGraph (directedBound 3)).src e = 0 ∧
      (potentialGraph (directedBound 3)).tgt e = 1 ∧
      (potentialGraph (directedBound 3)).label e = (3 : ℤ)) ∧
    ¬ (∃ e, (potentialGraph (directedBound 3)).src e = 1 ∧
      (potentialGraph (directedBound 3)).tgt e = 0 ∧
      (potentialGraph (directedBound 3)).label e = (3 : ℤ)) ∧
    ¬ (∃ e, (potentialGraph (directedBound 3)).src e = 0 ∧
      (potentialGraph (directedBound 3)).tgt e = 1 ∧
      (potentialGraph (directedBound 3)).label e = (4 : ℤ)) := by
  simp only [potentialGraph_edge_iff]
  decide

-- Lift the vertex type to a higher universe without lifting integer labels.
private def liftedBound : Matrix (ULift.{1} (Fin 2)) (ULift.{1} (Fin 2)) (WithTop ℤ) :=
  fun i j => directedBound 3 i.down j.down

private def liftedEdge : {e : ULift.{1} (Fin 2) × ULift.{1} (Fin 2) × ℤ //
    liftedBound e.1 e.2.1 = ↑e.2.2} :=
  ⟨(ULift.up 0, ULift.up 1, 3), by decide⟩

example : ((potentialGraph liftedBound).src liftedEdge, (potentialGraph liftedBound).tgt liftedEdge,
    (potentialGraph liftedBound).label liftedEdge) = (ULift.up 0, ULift.up 1, 3) :=
  potentialGraph_edge_data (m := liftedBound) liftedEdge

example : ∃ e, (potentialGraph liftedBound).src e = ULift.up 0 ∧
    (potentialGraph liftedBound).tgt e = ULift.up 1 ∧ (potentialGraph liftedBound).label e = 3 :=
  potentialGraph_edge_iff.2 (by decide)

-- Only the single finite entry matters; every other entry is top.
private theorem mem_directedBound {c : ℤ} {s : Fin 2 → ℤ} :
    s ∈ dbmDomain (directedBound c) ↔ s 1 - s 0 ≤ c := by
  rw [mem_dbmDomain_iff]
  constructor
  · intro h
    exact h 0 1 c (by simp [directedBound])
  · intro h i j d hd
    by_cases hij : i = 0 ∧ j = 1
    · obtain ⟨rfl, rfl⟩ := hij
      have hcd : c = d := by simpa [directedBound] using hd
      exact hcd ▸ h
    · simp [directedBound, hij] at hd

-- The first difference is 3, the second is 4.
example : (fun i : Fin 2 => if i = 0 then (1 : ℤ) else 4) ∈ dbmDomain (directedBound 3) ∧
    (fun i : Fin 2 => if i = 0 then (1 : ℤ) else 5) ∉ dbmDomain (directedBound 3) := by
  simp only [mem_directedBound]
  decide

-- Compare each matrix entry and check inclusion directly using the single finite edge.
example : (∀ i j, directedBound 3 i j ≤ directedBound 4 i j) ∧
    dbmDomain (directedBound 3) ⊆ dbmDomain (directedBound 4) := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro s hs
    exact mem_directedBound.2 (le_trans (mem_directedBound.1 hs) (by decide))

-- Both independent one-variable valuations have diagonal difference zero, whatever their value.
private theorem diagonalDomain (c : ℤ) (hc : 0 ≤ c) :
    dbmDomain (fun _ _ : Fin 1 => (↑c : WithTop ℤ)) = Set.univ := by
  ext s
  refine iff_of_true (mem_dbmDomain_iff.2 fun i j d h => ?_) (Set.mem_univ s)
  have hij : j = i := Subsingleton.elim _ _
  have hcd : c = d := WithTop.coe_injective h
  simpa only [hij, sub_self, ← hcd] using hc

example : dbmDomain (fun _ _ : Fin 1 => (↑(1 : ℤ) : WithTop ℤ)) =
      dbmDomain (fun _ _ => ↑(0 : ℤ)) ∧
    ¬ (∀ _ _ : Fin 1, (↑(1 : ℤ) : WithTop ℤ) ≤ ↑(0 : ℤ)) := by
  refine ⟨(diagonalDomain 1 (by decide)).trans (diagonalDomain 0 (by decide)).symm, ?_⟩
  exact fun h => (by decide : ¬ (↑(1 : ℤ) : WithTop ℤ) ≤ ↑(0 : ℤ)) (h 0 0)

private def sumBounds : Matrix (Fin 2 × Bool) (Fin 2 × Bool) (WithTop ℤ) :=
  fun i j => if i.2 = true ∧ j.2 = false ∧ i.1 ≠ j.1 then ↑(3 : ℤ) else ⊤

private theorem sumBounds_coherent : IsCoherent sumBounds := by
  rw [isCoherent_iff]
  refine ⟨?_, ?_, ?_⟩ <;> intro i j <;> fin_cases i <;> fin_cases j <;> decide

-- Independently compute the two finite entries' signed inequalities; both are x + y ≤ 3.
private theorem mem_sumBounds (s : Fin 2 → ℤ) :
    s ∈ octagonDomain sumBounds ↔ s 0 + s 1 ≤ 3 := by
  rw [mem_octagonDomain_iff]
  constructor
  · rintro ⟨_, h, _, _⟩
    have h₀ := h 0 1
    have h₁ : sumBounds (0, true) (1, false) = ↑(3 : ℤ) := by decide
    exact WithTop.coe_le_coe.mp (h₁ ▸ h₀)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i j
      simp [sumBounds]
    · intro i j
      fin_cases i <;> fin_cases j
      · exact le_top
      · exact WithTop.coe_le_coe.mpr h
      · have h' : s 1 + s 0 ≤ 3 := add_comm (s 0) (s 1) ▸ h
        exact WithTop.coe_le_coe.mpr h'
      · exact le_top
    · intro i j
      simp [sumBounds]
    · intro i j
      simp [sumBounds]

example : (fun i : Fin 2 => if i = 0 then (1 : ℤ) else 2) ∈ octagonDomain sumBounds ∧
    (fun _ : Fin 2 => (2 : ℤ)) ∉ octagonDomain sumBounds := by
  simp only [mem_sumBounds]
  decide

-- Public client: the independently described half-space is an octagon.
example : IsOctagon {s : Fin 2 → ℤ | s 0 + s 1 ≤ 3} :=
  isOctagon_iff.2 ⟨sumBounds, sumBounds_coherent, fun s => (mem_sumBounds s).symm⟩

private def unaryBounds : Matrix (Fin 1 × Bool) (Fin 1 × Bool) (WithTop ℤ) :=
  fun i j => if i.2 then (if j.2 then ⊤ else ↑(4 : ℤ)) else (if j.2 then ↑(2 : ℤ) else ⊤)

-- The two opposite-form bounds give 2x ≤ 4 and -2x ≤ 2, not x ≤ 4 and -x ≤ 2.
example (s : Fin 1 → ℤ) : s ∈ octagonDomain unaryBounds ↔ -1 ≤ s 0 ∧ s 0 ≤ 2 := by
  rw [mem_octagonDomain_iff]
  constructor
  · rintro ⟨_, hp, hn, _⟩
    have hup : s 0 + s 0 ≤ 4 := WithTop.coe_le_coe.mp (hp 0 0)
    have hlo : -(s 0 + s 0) ≤ 2 := WithTop.coe_le_coe.mp (hn 0 0)
    omega
  · intro h
    refine ⟨fun _ _ => le_top, ?_, ?_, fun _ _ => le_top⟩
    · intro i j
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact WithTop.coe_le_coe.mpr (by omega)
    · intro i j
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact WithTop.coe_le_coe.mpr (by omega)

-- With no signed indices there is just the empty assignment, and no inequality can fail.
private def noBounds : Matrix (Fin 0 × Bool) (Fin 0 × Bool) (WithTop ℤ) :=
  fun i _ => i.1.elim0

private theorem noBounds_domain : octagonDomain noBounds = Set.univ := by
  ext s
  exact iff_of_true (mem_octagonDomain.2 (mem_dbmDomain.2 fun i => i.1.elim0)) (Set.mem_univ s)

example : IsOctagon (Set.univ : Set (Fin 0 → ℤ)) :=
  isOctagon_def.2 ⟨noBounds, isCoherent_def.2 (fun i => i.1.elim0), noBounds_domain.symm⟩

-- The zero-variable concretization recovers the existing one-point abstract domain.
example : GaloisConnection (fun _ : Set (Fin 0 → ℤ) => PUnit.unit)
    (fun _ : PUnit => octagonDomain noBounds) := by
  simpa only [noBounds_domain] using
    (Cslib.AbstractInterpretation.top_domain_gc (State := Fin 0 → ℤ))

end Cslib.StaticAnalysis

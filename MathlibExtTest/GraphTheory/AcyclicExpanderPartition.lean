/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AcyclicExpanderPartition
import Mathlib.Data.Fintype.Prod

open Finset Digraph

-- Label each arc of the transitive tournament by its strictly increasing pair of endpoints.
private abbrev Arc (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}
private abbrev src {n : ℕ} (e : Arc n) := e.val.1
private abbrev dst {n : ℕ} (e : Arc n) := e.val.2

private theorem dag (n : ℕ) :
    (⟨fun u v ↦ ∃ e : Arc n, src e = u ∧ dst e = v⟩ : Digraph (Fin n)).IsAcyclic := by
  intro v h
  have lt_end {a b : Fin n} (p : Relation.TransGen
      (fun u v ↦ ∃ e : Arc n, src e = u ∧ dst e = v) a b) : a < b := by
    induction p with
    | single step => obtain ⟨e, rfl, rfl⟩ := step; exact e.prop
    | tail _ step ih => obtain ⟨e, rfl, rfl⟩ := step; exact ih.trans e.prop
  exact (lt_irrefl v) (lt_end h)

-- Singleton clusters qualify for every positive expansion parameter; all six arcs cross.
example {φ : ℝ} (hφ : 0 < φ) :
    ((univ : Finset (Arc 4)).filter (fun e ↦ src e ≠ dst e)).card = 6 := by
  have h := acyclic_expander_partition (src (n := 4)) dst id hφ (dag 4) (by
    intro k S
    have hempty : (univ.filter (fun e : Arc 4 ↦ src e = k ∧ dst e = k)) = ∅ :=
      filter_eq_empty_iff.mpr fun e _ h ↦ e.prop.ne (h.1.trans h.2.symm)
    simp [hempty])
  have hn := h.2.2 (fun _ _ he ↦ Subtype.ext he) (fun x y hne ↦ by
    rcases lt_or_gt_of_ne hne with hxy | hyx
    · exact ⟨⟨(x, y), hxy⟩, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(y, x), hyx⟩, .inr ⟨rfl, rfl⟩⟩)
  simpa [show Nat.choose 4 2 = 6 by decide] using hn

-- A cluster may contain multiple isolated vertices. Only internal arcs are ruled out.
example {φ : ℝ} (hφ : 0 < φ) :
    ((univ : Finset Empty).filter (fun _ ↦ (false : Bool) ≠ false)).card = 0 := by
  let s : Empty → Bool := Empty.elim
  have h := acyclic_expander_partition s s (fun _ ↦ false) hφ (by
    apply (isAcyclic_iff_wellFounded).mpr
    exact Subrelation.wf (r := fun _ _ : Bool ↦ False)
      (fun ⟨e, _⟩ ↦ e.elim) ⟨fun v ↦ Acc.intro v (fun _ h ↦ h.elim)⟩) (by simp)
  simpa only [Fintype.card_eq_zero] using h.2.1

-- Even two parallel arcs in a single cluster contradict any positive expansion parameter.
example {φ : ℝ} (hφ : 0 < φ) : ¬(∀ S : Finset (Fin 2),
    let vol (U : Finset (Fin 2)) := ((univ : Finset Bool).filter fun _ ↦ (0 : Fin 2) ∈ U).card +
      ((univ : Finset Bool).filter fun _ ↦ (1 : Fin 2) ∈ U).card
    φ * min (vol S : ℝ) (vol Sᶜ : ℝ) ≤
      (((univ : Finset Bool).filter fun _ ↦ (0 : Fin 2) ∈ S ∧ (1 : Fin 2) ∉ S).card : ℝ)) := by
  intro hexp
  let G : Digraph (Fin 2) := ⟨fun u v ↦ ∃ _ : Bool, (0 : Fin 2) = u ∧ (1 : Fin 2) = v⟩
  have hG : G.IsAcyclic := by
    apply Digraph.IsTopologicalOrder.isAcyclic (σ := (finCongr (Fintype.card_fin 2).symm))
    rintro _ _ ⟨_, rfl, rfl⟩
    decide
  have h := acyclic_expander_partition (fun _ : Bool ↦ (0 : Fin 2)) (fun _ ↦ 1) (fun _ ↦ ())
    hφ hG (by intro k S; simpa using hexp S)
  exact h.1 false rfl

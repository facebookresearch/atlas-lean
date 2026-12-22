/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.IrreducibleStateSpaces
import Mathlib.Tactic

/-! Tests for reachability, positive additivity and singular degradability in stochastic reaction
networks. -/

namespace DomainsTest.Biology.Biophysics.IrreducibleStateSpaces

open MathlibExt.Biology.Dynamics.ComplexBalanced Domains.Biology.Biophysics.IrreducibleStateSpaces

/-- One species and one degradation reaction `S → ∅`. -/
def degradation : ReactionNetwork Unit Unit := ⟨fun _ _ => 1, fun _ _ => 0⟩

/-- Mass-action propensity `x` for `S → ∅`. -/
def degradationRate : Unit → (Unit → ℕ) → ℝ := fun _ x => x ()

/-- Mass-action propensities satisfy the mass-action-type condition everywhere. -/
theorem degradation_isMassActionType : IsMassActionType degradation degradationRate Set.univ := by
  intro k x _
  simp only [degradationRate, degradation, Nat.cast_pos]
  constructor
  · intro h u
    exact h
  · intro h
    exact h ()

/-- With mass-action propensities, `S → ∅` takes one molecule to none. -/
theorem degradation_reaches : Reaches degradation degradationRate (fun _ => 1) (fun _ => 0) :=
  Relation.ReflTransGen.single ⟨(), by norm_num [degradationRate], fun _ => by
    simp [degradation]⟩

/-- Positive additivity then takes `z + 1` molecules to `z`. -/
example (z : ℕ) :
    Reaches degradation degradationRate (fun _ => 1 + z) (fun _ => 0 + z) :=
  (reaches_add (x₀ := fun _ => 1) (fun k x _ => degradation_isMassActionType k x trivial)
    (fun γ _ => rfl) (fun _ => z) degradation_reaches (by
      intro γ hγ
      have h := hγ ()
      simp only [stoich, degradation, Finset.univ_unique, Finset.sum_singleton] at h ⊢
      have h0 : γ default = 0 := by norm_num at h; exact h
      simp [h0])).2

/-- A propensity that is positive only at `x = 1` is not of mass-action type: the reaction can
fire from one molecule but not from two. -/
def onlyAtOne : Unit → (Unit → ℕ) → ℝ := fun _ x => if x () = 1 then 1 else 0

/-- Positive additivity needs the mass-action-type condition: with the propensity `onlyAtOne`,
one molecule reaches none, but two molecules reach only themselves. -/
example : Reaches degradation onlyAtOne (fun _ => 1) (fun _ => 0) ∧
    ¬ Reaches degradation onlyAtOne (fun _ => 2) (fun _ => 1) := by
  refine ⟨Relation.ReflTransGen.single ⟨(), by norm_num [onlyAtOne], fun _ => by
    simp [degradation]⟩, fun h => ?_⟩
  have key : ∀ y, Reaches degradation onlyAtOne (fun _ => 2) y → y = fun _ => 2 := by
    intro y hy
    induction hy with
    | refl => rfl
    | tail _ hbc ih =>
      subst ih
      obtain ⟨k, hk, -⟩ := hbc
      norm_num [onlyAtOne] at hk
  have := congrFun (key _ h) ()
  norm_num at this

/-- A free species `S` produced and degraded in pairs, `∅ → 2S → ∅`, with no bounded species. -/
def pairs : ReactionNetwork (Empty ⊕ Unit) (Fin 2) :=
  ⟨fun k _ => if k = 0 then 0 else 2, fun k _ => if k = 0 then 2 else 0⟩

/-- In `∅ → 2S → ∅` the species `S` is not singularly degradable (Section 4.3 of the source):
every combination of the two reactions changes `S` by an even number. -/
example : ¬ IsSingularlyDegradable pairs {()} () := by
  rintro ⟨a, -, h, -⟩
  simp only [pairs, Fin.sum_univ_two] at h
  norm_num at h
  omega

/-- In `∅ → S → ∅` the species `S` is singularly degradable: `S → ∅` lowers it by one. -/
example : IsSingularlyDegradable
    (⟨fun k _ => if k = 0 then 0 else 1, fun k _ => if k = 0 then 1 else 0⟩ :
      ReactionNetwork (Empty ⊕ Unit) (Fin 2)) {()} () := by
  refine ⟨fun k => if k = 0 then 0 else 1, ?_, ?_, fun j hj => absurd (Subsingleton.elim j ()) hj⟩
  · intro k hk
    fin_cases k
    · simp at hk
    · refine ⟨fun b => b.elim, fun b => b.elim, fun i _ => Finset.mem_singleton.2 rfl⟩
  · simp [Fin.sum_univ_two]

end DomainsTest.Biology.Biophysics.IrreducibleStateSpaces

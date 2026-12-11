/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.WattsStrogatzRewiring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Tests for replacement and shortcut small-world laws

A legal six-slot rewiring can split the six-cycle into two triangles. The shortcut law on
the same vertices never disconnects. The five-vertex lattice of width two is saturated:
even at rewiring probability one it stays complete.
-/

open SimpleGraph SimpleGraph.SmallWorld Set unitInterval
open scoped ENNReal

namespace SmallWorldTest

private abbrev V := Fin 6
private abbrev Slot := V × Fin 1
private abbrev T := Slot → V
private noncomputable def half : I := ⟨1 / 2, by constructor <;> norm_num⟩
private def initial (e : Slot) : V := e.1 + Fin.ofNat 6 (e.2.val + 1)
private def finish (e : Slot) : V := if e.1 = 2 then 0 else if e.1 = 5 then 3 else initial e
private def C (t : T) (i : V) := Finset.univ.filter fun v ↦ i ≠ v ∧
  ∀ r : Fin 1, t (i, r) ≠ v ∧ t (v, r) ≠ i
private theorem keep_pos : (0 : ℝ≥0∞) < toNNReal (unitInterval.symm half) := by
  apply ENNReal.coe_pos.mpr; apply NNReal.coe_pos.mp; change (0 : ℝ) < 1 - 1 / 2; norm_num
private theorem change_pos : (0 : ℝ≥0∞) < toNNReal half := by
  apply ENNReal.coe_pos.mpr; apply NNReal.coe_pos.mp; change (0 : ℝ) < 1 / 2; norm_num

private theorem possible (t : T) (e : Slot) (j : V)
    (choice : j = t e ∨ j ∈ C t e.1) : j ∈ (rewiredEndpoint half t e).support := by
  rw [PMF.mem_support_iff, rewiredEndpoint_prob half t e j]
  change (if (C t e.1).Nonempty then _ else _) ≠ 0
  by_cases non : (C t e.1).Nonempty
  · rw [ite_eq_left non]; rcases choice with rfl | hit
    · simp [keep_pos.ne']
    · have nz : (toNNReal half : ℝ≥0∞) * ((C t e.1).card : ℝ≥0∞)⁻¹ ≠ 0 :=
        mul_ne_zero change_pos.ne' (by simp)
      change (_ + (if j ∈ C t e.1 then _ else _)) ≠ _
      rw [ite_eq_left hit]; exact fun eq ↦ nz ((add_eq_zero.mp eq).2)
  · obtain rfl := choice.resolve_right (fun hit ↦ non ⟨j, hit⟩); simp [non]

-- At the beginning of the six-cycle the old target has probability 1/2, and each of the
-- three legal new targets has probability 1/6. The old target is not a fresh proposal.
example : (rewiredEndpoint half initial (0, 0) 1).toReal = 1 / 2 ∧
    (rewiredEndpoint half initial (0, 0) 3).toReal = 1 / 6 ∧
    rewiredEndpoint half initial (0, 0) 5 = 0 := by
  have prob (j : V) := rewiredEndpoint_prob half initial (0, 0) j
  have eq : C initial 0 = {2, 3, 4} := by decide
  have val (j : V) : rewiredEndpoint half initial (0, 0) j =
      (if j = 1 then (toNNReal (unitInterval.symm half) : ℝ≥0∞) else 0) +
      (if j ∈ ({2, 3, 4} : Finset V) then (toNNReal half : ℝ≥0∞) * (3 : ℝ≥0∞)⁻¹ else 0) := by
    have hh := prob j
    change _ = (if (C initial 0).Nonempty then _ else _) at hh
    rw [ite_eq_left (show (C initial 0).Nonempty from ⟨2, by decide⟩)] at hh
    change _ = (if j = 1 then _ else _) +
      (if j ∈ C initial 0 then _ * ((C initial 0).card : ℝ≥0∞)⁻¹ else _) at hh
    rw [eq] at hh; simpa [show ({2, 3, 4} : Finset V).card = 3 by decide] using hh
  rw [val, val, val]
  norm_num [half, unitInterval.symm, ENNReal.coe_toReal, unitInterval.coe_toNNReal]

private def scan := (List.finRange 1).flatMap (fun r ↦ (List.finRange 6).map (fun i ↦ (i, r)))
private def accepts (l : List Slot) (t : T) : Prop := match l with
  | [] => t = finish
  | e :: rest => (finish e = t e ∨ finish e ∈ C t e.1) ∧
      accepts rest (Function.update t e (finish e))
private instance (l : List Slot) (t : T) : Decidable (accepts l t) := by
  induction l generalizing t with
  | nil => exact inferInstanceAs (Decidable (t = finish))
  | cons e rest ih =>
    dsimp only [accepts]; let _ := ih (Function.update t e (finish e)); infer_instance

private theorem two_triangles : slotGraph finish ∈ (wattsStrogatz 6 1 half).support := by
  apply ((wattsStrogatz_scan 6 1 half).2.2.2 _).mpr
  have run (l : List Slot) (t : T) (ok : accepts l t) :
      l.foldr (fun e (rest : T → Prop) t ↦ ∃ j ∈ (rewiredEndpoint half t e).support,
        rest (Function.update t e j)) (fun t ↦ slotGraph t = slotGraph finish) t := by
    induction l generalizing t with
    | nil => exact congrArg slotGraph ok
    | cons e rest ih => exact ⟨finish e, possible _ _ _ ok.1, ih _ ok.2⟩
  exact run scan initial (by decide)

example : (∃ G ∈ (wattsStrogatz 6 1 half).support, ¬ G.Connected) ∧
    ∀ G ∈ (newmanWatts 6 1 half).support, G.Connected := by
  refine ⟨⟨_, two_triangles, ?_⟩,
    fun G h ↦ ((newmanWatts_shortcuts 6 1 (by decide) (by decide) half).1 G h).2⟩
  intro conn
  have chain := (SimpleGraph.reachable_iff_reflTransGen ..).mp (conn.preconnected (0 : V) 3)
  have edge (u v : V) (adj : (slotGraph finish).Adj u v) : u.val < 3 ↔ v.val < 3 := by
    obtain ⟨⟨e, eq⟩, _⟩ := (fromEdgeSet_adj ..).mp adj
    have sides : ∀ s : Slot, s.1.val < 3 ↔ (finish s).val < 3 := by decide
    rcases Sym2.eq_iff.mp eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact sides e
    · exact (sides e).symm
  have bad := chain.trans_induction_on (motive := fun {a b} _ ↦ a.val < 3 ↔ b.val < 3)
    (fun _ ↦ Iff.rfl) (fun h ↦ edge _ _ h) (fun _ _ h g ↦ h.trans g)
  exact (by decide : ¬(3 : V).val < 3) (bad.mp (by decide))

example : wattsStrogatz 5 2 1 = PMF.pure ⊤ := wattsStrogatz_saturated 2 1

open scoped Classical in
-- Independent shortcuts can repeat even at p=1: a fixed diagonal of the four-cycle is
-- still missing with probability (5/6)^4, whereas its lattice edges cannot disappear.
example : (((newmanWatts 4 1 1).map
    (fun G ↦ decide (¬ G.Adj (0 : Fin 4) 2))) true).toReal = (5 / 6 : ℝ) ^ 4 := by
  have notAdj : ¬ (ringLattice 4 1).Adj 0 2 := by
    rw [ringLattice, circulantGraph_adj]; decide
  rw [(newmanWatts_shortcuts 4 1 (by decide) (by decide) 1).2 _ _ (by decide) notAdj]
  norm_num [show Nat.choose 4 2 = 6 by decide, ENNReal.toReal_sub_of_le]

-- Two slots per source both target vertex 0, including loops at 0 and duplicate pairs.
example : rewiredEndpoint 1 (fun _ : Fin 3 × Fin 2 ↦ (0 : Fin 3)) (1, 0) 2 = 1 := by
  let t (_ : Fin 3 × Fin 2) := (0 : Fin 3)
  have h := rewiredEndpoint_prob 1 t (1, 0) 2
  let C := Finset.univ.filter (fun v : Fin 3 ↦ (1 : Fin 3) ≠ v ∧
    ∀ r : Fin 2, t (1, r) ≠ v ∧ t (v, r) ≠ 1)
  have hs : C = {2} := by decide
  change rewiredEndpoint 1 t (1, 0) 2 = _
  change _ = (if C.Nonempty then _ + (if (2 : Fin 3) ∈ C then
    _ * ((C.card : ℝ≥0∞)⁻¹) else 0) else _) at h
  simpa [hs, t] using h

end SmallWorldTest

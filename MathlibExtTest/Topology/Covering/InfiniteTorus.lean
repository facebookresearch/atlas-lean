/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Covering.InfiniteTorus
import Mathlib.Tactic

noncomputable section

open TorusDescent Set Function Filter

namespace InfiniteTorusTest

-- Two distinguished coordinates are coupled. Both single turns change sheets, but the
-- sum of the two turns closes; no product of independent coordinate subgroups does this.
private def mixed : Windings ℕ →+ ZMod 2 :=
  (Int.castAddHom (ZMod 2)).comp
    (Pi.evalAddMonoidHom (fun _ : ℕ ↦ ℤ) 2 + Pi.evalAddMonoidHom (fun _ : ℕ ↦ ℤ) 7)
private abbrev L := mixed.ker
private lemma cond : FiniteCoordinates L := by
  refine ⟨{2, 7}, fun n hn ↦ ?_⟩; change ((n 2 + n 7 : ℤ) : ZMod 2) = 0
  rw [hn 2 (by decide), hn 7 (by decide)]; norm_num
private lemma good : IsCoveringMap (projection L) := (model_covering_iff L).mpr cond
private def turn (j : ℕ) : Windings ℕ := Pi.single j 1
private abbrev closes (n : Windings ℕ) := good.monodromy (.mk (turns n))
  (⟨0, (projection L).map_zero⟩ : projection L ⁻¹' {0}) = ⟨0, (projection L).map_zero⟩
private lemma test_turn (n : Windings ℕ) : closes n ↔ ((n 2 + n 7 : ℤ) : ZMod 2) = 0 := by
  unfold closes; rw [← mem_lattice_iff, model_lattice]; rfl
example : ¬ closes (turn 2) ∧ ¬ closes (turn 7) ∧ closes (turn 2 + turn 7) := by
  simp only [test_turn]; norm_num [turn, Pi.single_apply]; decide

private lemma mixed_index : L.index = 2 := by
  have h : Surjective mixed := by
    intro z; let w : Windings ℕ := Pi.single 2 (z.val : ℤ)
    refine ⟨w, ?_⟩
    change ((w 2 + w 7 : ℤ) : ZMod 2) = z
    dsimp [w]
    simp
  rw [AddSubgroup.index_ker, mixed.range_eq_top.mpr h,
    Nat.card_congr (AddSubgroup.topEquiv : (⊤ : AddSubgroup (ZMod 2)) ≃+ ZMod 2).toEquiv,
    Nat.card_zmod]

-- The same fiber cardinalities do not imply the same local covering property: the second
-- quotient has two points over *every* tuple, but no covering can realize its subgroup.
example (x : UnitAddTorus ℕ) : Nat.card ((projection L) ⁻¹' {x}) = 2 ∧
    Nat.card ((projection paritySubgroup) ⁻¹' {x}) = 2 ∧ IsCoveringMap (projection L) ∧
    ¬ IsCoveringMap (projection paritySubgroup) := by
  refine ⟨(Nat.card_congr (fiberLabels L x)).trans ?_,
    (Nat.card_congr (fiberLabels paritySubgroup x)).trans ?_, good, ?_⟩
  · exact (AddSubgroup.index_eq_card L).symm.trans mixed_index
  · exact (AddSubgroup.index_eq_card paritySubgroup).symm.trans parity_obstruction.1
  · intro h; exact parity_obstruction.2 ((realized_iff _).mpr ((model_covering_iff _).mp h))

-- All windings supported on a finite set belong to the parity subgroup. This is very different
-- from containing *every* winding that is zero on a finite set: the all-ones vector is excluded.
example (n : Windings ℕ) (hn : (Function.support n).Finite) : n ∈ paritySubgroup := by
  apply (mem_parity_iff _).mpr
  filter_upwards [hn.compl_mem_hyperfilter] with i hi
  rw [show n i = 0 from notMem_support.mp hi]; simp
example : (fun _ : ℕ ↦ (1 : ℤ)) ∉ paritySubgroup := by
  rw [mem_parity_iff]; intro h
  obtain ⟨i, hi⟩ := h.exists; simp at hi

-- Infinite index is possible. Projection modulo the subgroup of all vectors vanishing at
-- index 9 has infinitely many sheets but imposes no condition on the complementary torus.
example : let K := (Pi.evalAddMonoidHom (fun _ : ℕ ↦ ℤ) 9).ker
    IsCoveringMap (projection K) ∧ Infinite ((Windings ℕ) ⧸ K) := by
  dsimp only; constructor
  · apply (model_covering_iff _).mpr; exact ⟨{9}, fun n hn ↦ hn 9 (by simp)⟩
  · let f := Pi.evalAddMonoidHom (fun _ : ℕ ↦ ℤ) 9
    let e := QuotientAddGroup.quotientKerEquivOfSurjective f (fun a ↦ ⟨fun _ ↦ a, rfl⟩)
    exact e.infinite_iff.mpr inferInstance

-- At the zero subgroup the criterion reduces to finiteness of the entire index set.
example (ι : Type*) : Realized (⊥ : AddSubgroup (Windings ι)) ↔ Finite ι := by
  classical
  rw [realized_iff]; constructor
  · rintro ⟨F, hF⟩
    have hall (i : ι) : i ∈ F := by
      by_contra hi
      let n : Windings ι := Pi.single i 1
      have hz : n = 0 := hF n fun j hj ↦ by
        have hji : j ≠ i := fun eq ↦ hi (eq ▸ hj)
        simp [n, hji]
      have bad := congrFun hz i; simp [n] at bad
    exact Finite.of_surjective (Subtype.val : F → ι) (fun i ↦ ⟨⟨i, hall i⟩, rfl⟩)
  · intro h; let := Fintype.ofFinite ι
    exact ⟨Finset.univ, fun n hn ↦ funext fun i ↦ hn i (Finset.mem_univ _)⟩

end InfiniteTorusTest

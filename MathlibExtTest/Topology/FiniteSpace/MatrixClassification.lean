/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FiniteSpace.MatrixClassification
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # Signed cover matrices distinguish multiplicities, covers and their orientations. -/

open Set Topology Topology.FiniteIncidence Relation

noncomputable section
namespace IncidenceTest

-- This matrix encodes the whole strict order instead of its covers. The extra positive
-- (0,2) entry is forbidden; skew symmetry and the diagonal tests alone would accept it.
private abbrev shortcut : Matrix (Fin 3) (Fin 3) ℤ := !![1, 1, 1; -1, 2, 1; -1, -1, 1]
example : ¬ Admissible shortcut := by
  intro h
  have eq := h.noChord 0 2 [1] (by decide) (by decide)
    (List.IsChain.cons_cons (show Edge shortcut 0 1 from ⟨by decide, rfl⟩)
      (.cons_cons (show Edge shortcut 1 2 from ⟨by decide, rfl⟩) (.singleton _)))
  exact (by decide : shortcut 0 2 ≠ 0) eq

-- A directed four-cycle has no two-edge shortcut. The three-edge path back toward the
-- starting vertex detects the negative endpoint entry instead.
private abbrev cycle : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 0, -1; -1, 1, 1, 0; 0, -1, 1, 1; 1, 0, -1, 1]
example : ¬ Admissible cycle := by
  intro h
  have eq := h.noChord 0 3 [1, 2] (by decide) (by decide)
    (.cons_cons (show Edge cycle 0 1 from ⟨by decide, rfl⟩)
      (.cons_cons (show Edge cycle 1 2 from ⟨by decide, rfl⟩)
        (.cons_cons (show Edge cycle 2 3 from ⟨by decide, rfl⟩) (.singleton _))))
  exact (by decide : cycle 0 3 ≠ 0) eq

private abbrev low (i : Fin 2) : ℕ := if i = 0 then 2 else 1
private abbrev high (i : Fin 2) : ℕ := if i = 0 then 1 else 2
private abbrev A := coverMatrix low
private abbrev B := coverMatrix high
private lemma validA : Admissible A :=
  admissible_coverMatrix low (by intro i; fin_cases i <;> decide)
private lemma validB : Admissible B :=
  admissible_coverMatrix high (by intro i; fin_cases i <;> decide)
private lemma cover01 : (0 : Fin 2) ⋖ 1 := ⟨by decide, by intro i; fin_cases i <;> simp⟩

-- Both spaces have three points, two minimal neighborhoods, and the same unweighted
-- chain. Moving the multiplicity from its bottom to its top does not give a homeomorphism.
example : letI := validA.topology
    letI := validB.topology
    Nat.card (Realization A) = 3 ∧ Nat.card (Realization B) = 3 ∧
      Nat.card (range (fun x : Realization A => nhdsKer {x})) = 2 ∧
      ¬ Nonempty (Realization A ≃ₜ Realization B) := by
  let := validA.topology; let := validB.topology
  have ca := validA.realize.trace_eq
  have cb := validB.realize.trace_eq
  simp only [Matrix.trace_fin_two, A, B, coverMatrix_diag] at ca cb
  have sz := validA.realize.size_eq_basis
  refine ⟨by change (3 : ℤ) = (Nat.card (Realization A) : ℤ) at ca; exact_mod_cast ca.symm,
    by change (3 : ℤ) = (Nat.card (Realization B) : ℤ) at cb; exact_mod_cast cb.symm,
    by rw [← sz, Nat.card_fin], ?_⟩
  intro h
  obtain ⟨e, he⟩ := (validA.realize.homeomorphic_iff_relabel validB.realize).mp h
  have hd := he 0 0; simp only [A, B, coverMatrix_diag] at hd
  have e0 : e 0 = 1 := by
    generalize hz : e 0 = z at hd ⊢; fin_cases z
    · exact ((by decide : (2 : ℤ) ≠ 1) hd).elim
    · rfl
  have e1 : e 1 = 0 := by
    generalize hz : e 1 = z; fin_cases z
    · rfl
    · exact (show (0 : Fin 2) ≠ 1 by decide) (e.injective (e0.trans hz.symm)) |>.elim
  have pos := ((coverMatrix_edge low 0 1).mpr cover01).2
  have pos := (he 0 1).symm.trans pos
  rw [e0, e1] at pos
  exact (by decide : ¬ (1 : Fin 2) < 0) (((coverMatrix_edge high 1 0).mp ⟨by decide, pos⟩).lt)

-- A diagonal one is a singleton fiber, not a self-loop. The two distinct bottom copies
-- in the other fiber cannot be distinguished by opens, but the upper point can.
example : letI := validA.topology
    ∃ x y z : Realization A, x ≠ y ∧ Inseparable x y ∧ x ⤳ z ∧ ¬ z ⤳ x := by
  let := validA.topology
  have n : (A 0 0).toNat = 2 := by simp only [A, coverMatrix_diag]; decide
  have m : (A 1 1).toNat = 1 := by simp only [A, coverMatrix_diag]; decide
  let x : Realization A := ⟨0, ⟨0, by omega⟩⟩
  let y : Realization A := ⟨0, ⟨1, by omega⟩⟩
  let z : Realization A := ⟨1, ⟨0, by omega⟩⟩
  have cmp (a b : Realization A) : a ⤳ b ↔ a.index ≤ b.index := by
    rw [validA.realize.compares, Admissible.realize_label, Admissible.realize_label, ← le_iff_reach]
  exact ⟨x, y, z, fun he => (by decide : (0 : ℕ) ≠ 1) (congrArg (fun q => q.copy.val) he),
    ((cmp x y).mpr le_rfl).antisymm ((cmp y x).mpr le_rfl),
    (cmp x z).mpr (show (0 : Fin 2) ≤ 1 by decide),
    fun hz => (by decide : ¬ (1 : Fin 2) ≤ 0) ((cmp z x).mp hz)⟩

-- A change of numbering, unlike a change of weights with the order held fixed, is allowed.
-- This raw matrix reverses both indices. Check the sign reversal and where the homeomorphism
-- sends the label of every point, not just existence of an abstract equivalence.
private abbrev renamed : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 1, 2]
private lemma renamed_ok : Admissible renamed where
  positive := by decide
  skew := by intro i j h; fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide
  entries := by intro i j h; fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide
  noChord a b m hm hn _ := by
    have hlen := hn.length_le_card
    simp only [List.length_cons, List.length_append, Fintype.card_fin] at hlen
    cases m with
    | nil => contradiction
    | cons _ _ => simp only [List.length_cons] at hlen; omega

example : letI := validA.topology
    letI := renamed_ok.topology
    ∃ f : Realization A ≃ₜ Realization renamed,
      ∀ x, (f x).index = Equiv.swap (0 : Fin 2) 1 x.index := by
  let := validA.topology; let := renamed_ok.topology
  let e := Equiv.swap (0 : Fin 2) 1
  have eq (i j : Fin 2) : A i j = renamed (e i) (e j) := by
    fin_cases i <;> fin_cases j
    · exact (coverMatrix_diag low 0).trans (by decide)
    · exact ((coverMatrix_edge low 0 1).mpr cover01).2.trans (by decide)
    · have h := validA.skew 1 0 (by decide)
      rw [show A 0 1 = 1 from ((coverMatrix_edge low 0 1).mpr cover01).2] at h
      exact h.trans (by decide)
    · exact (coverMatrix_diag low 1).trans (by decide)
  obtain ⟨f, hf⟩ := validA.realize.homeomorph_of_relabel renamed_ok.realize e eq
  refine ⟨f, fun x => ?_⟩
  simpa only [Admissible.realize_label] using hf x

-- With no labels there are no copies. The inverse sends the empty matrix class back
-- to the homeomorphism class of its realization, also at matrix size zero.
example : let D : Datum := ⟨Fin 0, coverMatrix (fun _ => 1),
      admissible_coverMatrix _ (fun _ => Nat.zero_lt_one)⟩
    IsEmpty (Realization D.matrix) ∧ classEquiv.symm (Quot.mk _ D) = Quot.mk _ (decode D) := by
  intro D; exact ⟨⟨fun x => Fin.elim0 x.index⟩, classEquiv_symm_apply D⟩

-- Start with an independently defined topology, rather than the matrix realization.
-- In the indiscrete three-point space there is only one label, whose diagonal entry is three.
example : letI : TopologicalSpace (Fin 3) := ⊤
    ∃ i : range (fun x : Fin 3 => nhdsKer {x}),
      (∀ j, j = i) ∧ incidence (Fin 3) i i = 3 := by
  let : TopologicalSpace (Fin 3) := ⊤
  let : IndiscreteTopology (Fin 3) := ⟨rfl⟩
  let P := canonical (Fin 3)
  let i := P.label 0
  have same (j) : j = i := by
    obtain ⟨x, rfl⟩ := P.onto j
    apply Subtype.ext; simp only [i, P, canonical_label]
    rw [nhdsKer_singleton_eq_ker_nhds, nhdsKer_singleton_eq_ker_nhds,
      (Inseparable.all x (0 : Fin 3)).nhds_eq]
  refine ⟨i, same, ?_⟩
  have g : {x // P.label x = i} ≃ Fin 3 :=
    ⟨Subtype.val, fun x => ⟨x, same _⟩, fun _ => rfl, fun _ => rfl⟩
  rw [P.weight, Nat.card_congr g, Nat.card_fin]; rfl

end IncidenceTest

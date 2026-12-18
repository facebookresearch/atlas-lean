/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.TranslationalTilings
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Tests for translational tilings by finitely many tiles

Instances of the predicates and problems of `Cslib.TranslationalTilingsWanted`:

* the tile `{0, 1}` tiles `ℤ` with the even integers as translation set, and with every integer
  as translation set it tiles nothing, since its translates overlap;
* the input with lattice basis `(1)`, one representative and the one-cell tile is valid and
  accepted, while an input with a zero modulus is rejected;
* the unit square tiles the plane, through its integer translates, so the list holding the one
  cell `0` once is accepted for `k = 1`; repeating that cell list does not change the decoded set
  of tiles, so the doubled list is rejected for `k = 2`; and no tile at all tiles nothing.
-/

namespace CSLibExtTest.TheoryOfComputation.TranslationalTilings

open scoped Pointwise
open MetaMathlibExt Cslib.TranslationalTilingsWanted

-- The tiling predicates of `ℤ`.
private abbrev Z : TranslationalTilingDefinitions ℤ := translational_tiling_definitions ℤ

/-! ### Monotilings of `ℤ` -/

-- The tile `{0, 1}` tiles `ℤ` with the even integers as translation set.
example : Z.monotiling {n | Even n} {0, 1} Set.univ := by
  rw [Z.monotiling_spec, Z.groupTiling_disjointUnion]
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_iUnion, Set.mem_vadd_set, Finset.coe_insert, Finset.coe_singleton,
      Set.mem_insert_iff, Set.mem_singleton_iff, vadd_eq_add, Set.mem_ofPred_eq, exists_prop,
      Set.mem_univ, iff_true]
    rcases Int.even_or_odd x with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨0, x, ⟨k, hk⟩, 0, Or.inl rfl, add_zero x⟩
    · exact ⟨0, x - 1, ⟨k, by omega⟩, 1, Or.inr rfl, by omega⟩
  · rintro ⟨j, a⟩ ⟨m, hm⟩ ⟨k, b⟩ ⟨n, hn⟩ hne
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨f, hf, rfl⟩ ⟨g, hg, hgf⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, vadd_eq_add] at hf hg hgf hm hn
    apply hne
    rw [Subsingleton.elim j k]
    congr 1
    omega

-- With every integer as translation set, the translates `0 + {0, 1}` and `1 + {0, 1}` share the
-- point `1`, so `{0, 1}` tiles no set.
example (E : Set ℤ) : ¬ Z.monotiling Set.univ {0, 1} E := by
  rw [Z.monotiling_spec, Z.groupTiling_disjointUnion]
  rintro ⟨-, hdisj⟩
  have h01 : Disjoint ((0 : ℤ) +ᵥ ((({0, 1} : Finset ℤ)) : Set ℤ))
      ((1 : ℤ) +ᵥ ((({0, 1} : Finset ℤ)) : Set ℤ)) :=
    hdisj (x := (0, 0)) (Set.mem_univ _) (y := (0, 1)) (Set.mem_univ _) (by simp)
  have h0 : (1 : ℤ) ∈ (0 : ℤ) +ᵥ ((({0, 1} : Finset ℤ)) : Set ℤ) :=
    Set.mem_vadd_set.mpr ⟨1, by simp, by simp⟩
  have h1 : (1 : ℤ) ∈ (1 : ℤ) +ᵥ ((({0, 1} : Finset ℤ)) : Set ℤ) :=
    Set.mem_vadd_set.mpr ⟨0, by simp, by simp⟩
  exact Set.disjoint_left.mp h01 h0 h1

/-! ### Finite group inputs -/

-- The input with no cyclic factor, the lattice basis `(1)` of `ℤ`, the representative `0` and
-- the one-cell tile `{0}`.
private abbrev unitInput : GroupTilingInput where
  dimension := 1
  moduli := []
  tiles := [[0]]
  latticeBasis := fun _ _ => 1
  representatives := [0]

private theorem inputLattice_unitInput : inputLattice unitInput = ⊤ := by
  refine eq_top_iff.mpr fun v _ => ?_
  have hv : v = v 0 • (fun _ => 1 : Fin 1 → ℤ) := by
    funext i
    rw [Subsingleton.elim i 0]
    simp
  rw [hv]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self (0 : Fin 1))) _

private theorem groupInputValid_unitInput : groupInputValid unitInput := by
  refine ⟨by simp, ?_, ?_⟩
  · refine linearIndependent_unique_iff.mpr fun h => ?_
    simpa using congrFun h 0
  · rw [inputLattice_unitInput]
    infer_instance

-- The one-cell tile tiles the region `ℤ`, each point being covered by its own translate.
example : Z.groupProblem unitInput := by
  rw [Z.groupProblem_spec]
  refine ⟨groupInputValid_unitInput, fun _ => Set.univ, ?_, ?_⟩
  · rw [range_translationSum]
    refine (Set.eq_univ_of_forall fun x => ?_).trans
      (Set.eq_univ_of_forall fun x => ?_).symm
    · simp only [Set.mem_iUnion, Set.mem_univ, exists_true_left]
      refine ⟨⟨0, by simp⟩, x, Set.mem_vadd_set.mpr ⟨0, ?_, add_zero x⟩⟩
      simp [groupTiles]
    · refine ⟨0, List.mem_singleton_self _, x.1, ?_, ?_⟩
      · rw [inputLattice_unitInput]
        exact AddSubgroup.mem_top _
      · refine Prod.ext (by simp) (funext fun i => Fin.elim0 i)
  · rw [injective_translationSum_iff]
    rintro ⟨j, a⟩ - ⟨k, b⟩ - hne
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨f, hf, rfl⟩ ⟨g, hg, hgf⟩
    have hf0 : f = 0 := by simpa [groupTiles] using hf
    have hg0 : g = 0 := by simpa [groupTiles] using hg
    subst hf0 hg0
    have hj : j.val = 0 := by have := j.isLt; change j.val < 1 at this; omega
    have hk : k.val = 0 := by have := k.isLt; change k.val < 1 at this; omega
    apply hne
    rw [Fin.ext (hj.trans hk.symm)]
    simpa using hgf.symm

-- A zero modulus makes an input invalid, so it is rejected whatever its tiles.
example (I : GroupTilingInput) (h : 0 ∈ I.moduli) : ¬ Z.groupProblem I := by
  rw [Z.groupProblem_spec]
  rintro ⟨⟨hmod, -⟩, -⟩
  exact lt_irrefl 0 (hmod 0 h)

/-! ### Polyominoes -/

-- The cell `0` of `ℤ²`, and the monomino made of it.
private def origin : latticeCell 2 := fun _ => 0

private def monomino : Finset (latticeCell 2) := {origin}

private theorem isPolycubeCells_monomino : isPolycubeCells 2 monomino := by
  refine ⟨Finset.singleton_nonempty _, fun x hx y hy => ?_⟩
  rw [monomino, Finset.mem_singleton] at hx hy
  subst hx hy
  exact Relation.ReflTransGen.refl

private theorem polyominoShape_monomino :
    polyominoShape monomino = Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1) := by
  ext x
  simp [polyominoShape, monomino, origin]

-- The integer translates of the closed unit square cover the plane.
private theorem iUnion_integer_translates :
    (⋃ v ∈ Set.range (fun z : Fin 2 → ℤ => fun i => (z i : ℝ)),
      v +ᵥ polyominoShape monomino) = Set.univ := by
  refine Set.eq_univ_of_forall fun x => ?_
  simp only [Set.mem_iUnion, Set.mem_range, exists_prop, exists_exists_eq_and,
    polyominoShape_monomino]
  refine ⟨fun i => ⌊x i⌋, Set.mem_vadd_set.mpr ⟨fun i => x i - ⌊x i⌋, ?_, ?_⟩⟩
  · simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    intro i
    have h1 := Int.floor_le (x i)
    have h2 := Int.lt_floor_add_one (x i)
    constructor <;> linarith
  · funext i
    simp

-- Two different integer translates of the unit square have disjoint interiors, the open squares.
private theorem interior_translate (v : Fin 2 → ℝ) :
    interior (v +ᵥ polyominoShape monomino) =
      v +ᵥ Set.pi Set.univ (fun _ => Set.Ioo (0 : ℝ) 1) := by
  rw [interior_vadd, polyominoShape_monomino, interior_pi_set Set.finite_univ]
  simp

-- The unit square tiles the plane by its integer translates.
private theorem planeTiling_monomino : Z.planeTiling {monomino} := by
  rw [Z.planeTiling_spec]
  refine ⟨by simpa using isPolycubeCells_monomino,
    fun _ => Set.range (fun z : Fin 2 → ℤ => fun i => (z i : ℝ)), ?_, ?_⟩
  · simpa using iUnion_integer_translates
  · rintro ⟨p, v⟩ ⟨hp, z, rfl⟩ ⟨q, w⟩ ⟨hq, y, rfl⟩ hne
    simp only [Finset.mem_singleton] at hp hq
    subst hp hq
    refine Set.disjoint_left.mpr fun x hx hx' => hne ?_
    dsimp only at hx hx'
    rw [interior_translate, Set.mem_vadd_set] at hx hx'
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨u', hu', hu'x⟩ := hx'
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Ioo, forall_const] at hu hu'
    refine Prod.ext rfl (funext fun i => ?_)
    have h := congrFun hu'x i
    simp only [vadd_eq_add, Pi.add_apply] at h
    obtain ⟨hu1, hu2⟩ := hu i
    obtain ⟨hu'1, hu'2⟩ := hu' i
    have hlt : ((y i : ℤ) : ℝ) < (z i : ℝ) + 1 := by linarith
    have hgt : ((z i : ℤ) : ℝ) < (y i : ℝ) + 1 := by linarith
    have h3 : y i < z i + 1 := by exact_mod_cast hlt
    have h4 : z i < y i + 1 := by exact_mod_cast hgt
    have h5 : z i = y i := by omega
    simp [h5]

private theorem polyominoTiles_single : polyominoTiles [[origin]] = {monomino} := by
  simp [polyominoTiles, monomino]

private theorem polyominoTiles_double : polyominoTiles [[origin], [origin]] = {monomino} := by
  simp [polyominoTiles, monomino]

-- The list holding the cell list `[0]` once encodes one tile, which tiles the plane.
example : Z.polyominoProblem 1 [[origin]] := by
  rw [Z.polyominoProblem_spec, polyominoTiles_single]
  exact ⟨Finset.card_singleton _, planeTiling_monomino⟩

-- Repeating a cell list does not add a tile: the doubled list still decodes to one tile.
example : ¬ Z.polyominoProblem 2 [[origin], [origin]] := by
  rw [Z.polyominoProblem_spec, polyominoTiles_double, Finset.card_singleton]
  rintro ⟨h, -⟩
  exact absurd h (by decide)

-- No tile covers nothing, so the empty set of tiles does not tile the plane.
example : ¬ Z.planeTiling ∅ := by
  rw [Z.planeTiling_spec]
  rintro ⟨-, A, hcover, -⟩
  have h0 : (0 : Fin 2 → ℝ) ∈ (Set.univ : Set (Fin 2 → ℝ)) := Set.mem_univ _
  rw [← hcover] at h0
  simp at h0

end CSLibExtTest.TheoryOfComputation.TranslationalTilings

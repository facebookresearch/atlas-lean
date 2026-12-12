/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.Units.Regulator
import Mathlib.Tactic

/-!
# The regulator from a positive real quadratic fundamental unit

Use the deleted-row determinant of the actual unit lattice. In signature $(2,0)$ its single
entry is the logarithm at the surviving real place. The index of the given unit modulo
torsion is one; for a proper power the same determinant would compute a multiple instead.
-/

namespace MathlibExt.NumberTheory
open NumberField NumberField.InfinitePlace NumberField.Units
open scoped NumberField

/-- **The real quadratic regulator is the logarithm of a fundamental unit greater than one.**
The hypothesis on the subgroup says that the given unit generates all units modulo torsion.
At the other real place its logarithm has the opposite sign; the norm may be either sign.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 15,
Example 15.17, p. 10, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes15.pdf>. -/
public theorem real_quadratic_regulator_eq_log_of_fundamental_unit
    (K : Type*) [Field K] [NumberField K] (hd : Module.finrank ℚ K = 2)
    (hr : ∀ w : InfinitePlace K, w.IsReal) (ε : (𝓞 K)ˣ)
    (gen : Subgroup.zpowers ε ⊔ torsion K = ⊤) (w : InfinitePlace K) (hε : 1 < w (ε : K)) :
    regulator K = Real.log (w (ε : K)) ∧
      ∀ v : InfinitePlace K, v ≠ w → Real.log (v (ε : K)) = -Real.log (w (ε : K)) := by
  classical
  have emptyC : IsEmpty {v : InfinitePlace K // v.IsComplex} :=
    ⟨fun v ↦ ((not_isReal_iff_isComplex).mpr v.2) (hr v)⟩
  have cn : nrComplexPlaces K = 0 := Fintype.card_eq_zero
  have N := card_add_two_mul_card_eq_rank K
  have card := card_eq_nrRealPlaces_add_nrComplexPlaces K
  have c2 : Fintype.card (InfinitePlace K) = 2 := by omega
  have rk : rank K = 1 := by simp [rank,c2]
  obtain ⟨e⟩ := Fintype.card_eq.mp (c2.trans (Fintype.card_fin 2).symm)
  have other (u : InfinitePlace K) : ∃ v, v ≠ u := by
    by_cases h : e u = 0
    · exact ⟨e.symm 1,fun eq ↦ by have := congrArg e eq; simp [h] at this⟩
    · exact ⟨e.symm 0,fun eq ↦ h (by simpa using (congrArg e eq).symm)⟩
  have pair {u v : InfinitePlace K} (h : u ≠ v) : ({u,v} : Finset _) = Finset.univ := by
    apply Finset.eq_univ_of_card; simp [h,c2]
  obtain ⟨v,hv⟩ := other w
  let T := {u : InfinitePlace K // u ≠ v}
  let un : Unique T := {
    default := ⟨w,hv.symm⟩
    uniq := fun u ↦ by
      have h : u.val ∈ ({w,v} : Finset _) := pair hv.symm ▸ Finset.mem_univ _
      exact Subtype.ext ((Finset.mem_insert.mp h).resolve_right (by simpa using u.property))}
  let t := Fintype.equivOfCardEq (α := T) (β := Fin (rank K)) (by simp [rk])
  let U := fun _ : Fin (rank K) ↦ ε
  have idx := regOfFamily_div_regulator U
  have ran : Set.range U = {ε} := by
    ext a; constructor
    · rintro ⟨i,rfl⟩; rfl
    · rintro rfl; exact ⟨⟨0,by omega⟩,rfl⟩
  rw [ran,← Subgroup.zpowers_eq_closure,gen,Subgroup.index_top,Nat.cast_one,
    div_eq_one_iff_eq (regulator_ne_zero K)] at idx
  have det := regOfFamily_eq_det U v t
  rw [Matrix.det_unique] at det
  change regOfFamily U = |(mult w : ℝ)*Real.log (w (ε:K))| at det
  rw [(hr w).mult_eq_one,Nat.cast_one,one_mul,abs_of_pos (Real.log_pos hε)] at det
  refine ⟨idx.symm.trans det,?_⟩
  intro q hq; have S := sum_mult_mul_log ε
  rw [← pair hq,Finset.sum_pair hq,(hr w).mult_eq_one,(hr q).mult_eq_one] at S
  push_cast at S; linarith

end MathlibExt.NumberTheory

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.CongruenceDoubleCoset

/-!
# Tests for finite congruence double-coset decompositions

At level 2, positive rational dilations give finite quotients and finite enumerations
with unique coset membership. Integral and nonintegral dilations exclude concrete
matrices from the intersection subgroup.

Source: J. S. Milne, *Modular Functions and Modular Forms*, version 1.31 (2017),
Chapter I, §5, Lemmas 5.29–5.30, p. 80,
[course notes](https://www.jmilne.org/math/CourseNotes/MF.pdf).
-/

open scoped Pointwise

namespace MathlibExtTest.NumberTheory.CongruenceDoubleCoset

open CongruenceSubgroup

private def dilation (q : ℚ) (hq : q ≠ 0) : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  ⟨!![q, 0; 0, 1], !![q⁻¹, 0; 0, 1], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hq], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, hq]⟩

private theorem finite_unique_decomposition (q : ℚ) (hq : 0 < q)
    (I : Type*) (β : I → Gamma0 2) :
    let α := dilation q (ne_of_gt hq)
    let e := Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ
    let H := (Gamma0 2).map e
    let K := Gamma0 2 ⊓ H.comap ((MulAut.conj α).toMonoidHom.comp e)
    (hcover : (Gamma0 2 : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)) =
      ⋃ i, MulOpposite.op (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ) •
        (K : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ))) →
    (hdisjoint : Pairwise fun i j =>
      Disjoint
        (MulOpposite.op (β i : Matrix.SpecialLinearGroup (Fin 2) ℤ) •
          (K : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))
        (MulOpposite.op (β j : Matrix.SpecialLinearGroup (Fin 2) ℤ) •
          (K : Set (Matrix.SpecialLinearGroup (Fin 2) ℤ)))) →
    Finite (Gamma0 2 ⧸ K.subgroupOf (Gamma0 2)) ∧
      ∃ s : Finset I, (∀ i, i ∈ s) ∧
        ∀ x ∈ DoubleCoset.doubleCoset α (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) H,
          ∃! i, x ∈ MulOpposite.op (α * e (β i)) •
            (H : Set (Matrix.GeneralLinearGroup (Fin 2) ℚ)) := by
  classical
  intro α e H K hcover hdisjoint
  have hα : 0 < (Matrix.GeneralLinearGroup.det α : ℚ) := by
    simpa [α, dilation, Matrix.GeneralLinearGroup.det, Matrix.det_fin_two] using hq
  have h := finiteIndex_inter_conj_and_doubleCoset_decomposition
    2 (Gamma0 2) α (by decide) (Gamma1_in_Gamma0 2) le_rfl hα
  have hdecomp := h.2 I β hcover hdisjoint
  have : (K.subgroupOf (Gamma0 2)).FiniteIndex :=
    Subgroup.isFiniteRelIndex_iff_finiteIndex.mp h.1
  have : Finite I := hdecomp.1
  let : Fintype I := Fintype.ofFinite I
  refine ⟨Subgroup.finite_quotient_of_finiteIndex, Finset.univ, by simp, ?_⟩
  intro x hx
  rw [hdecomp.2.1] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra hji
  exact Set.disjoint_left.mp (hdecomp.2.2 hji) hj hi

private def lowerTwo : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; 2, 1], by norm_num [Matrix.det_fin_two]⟩

private def upperOne : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 1; 0, 1], by norm_num [Matrix.det_fin_two]⟩

example :
    let e := Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ
    let α := dilation 2 (by norm_num)
    let H := (Gamma0 2).map e
    lowerTwo ∈ Gamma0 2 ∧
      lowerTwo ∉ Gamma0 2 ⊓ H.comap ((MulAut.conj α).toMonoidHom.comp e) := by
  intro e α H
  constructor
  · change (2 : ZMod 2) = 0
    decide
  · intro hk
    obtain ⟨z, hz, heq⟩ := Subgroup.mem_map.mp hk.2
    change e z = α * e lowerTwo * α⁻¹ at heq
    have hentry := congrArg
      (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 1 0)
      heq
    simp only [e, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix] at hentry
    have hz10 : z 1 0 = 1 := by
      norm_num [α, dilation, lowerTwo, Matrix.SpecialLinearGroup.map,
        Matrix.mul_apply, Matrix.vecMul,
        dotProduct] at hentry
      exact_mod_cast hentry
    have hz0 := Gamma0_mem.mp hz
    rw [hz10] at hz0
    norm_num at hz0

example :
    let e := Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℚ
    let α := dilation (1 / 2) (by norm_num)
    let H := (Gamma0 2).map e
    upperOne ∈ Gamma0 2 ∧
      upperOne ∉ Gamma0 2 ⊓ H.comap ((MulAut.conj α).toMonoidHom.comp e) := by
  intro e α H
  constructor
  · change (0 : ZMod 2) = 0
    rfl
  · intro hk
    obtain ⟨z, _, heq⟩ := Subgroup.mem_map.mp hk.2
    change e z = α * e upperOne * α⁻¹ at heq
    have hentry := congrArg
      (fun g : Matrix.GeneralLinearGroup (Fin 2) ℚ => (g : Matrix (Fin 2) (Fin 2) ℚ) 0 1)
      heq
    simp only [e, Matrix.GeneralLinearGroup.coe_mul,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix] at hentry
    have hz01 : (z 0 1 : ℚ) = 1 / 2 := by
      simpa [α, dilation, upperOne, Matrix.SpecialLinearGroup.map,
        Matrix.mul_apply, Matrix.vecMul, dotProduct]
        using hentry
    have htwice : (2 : ℚ) * (z 0 1 : ℚ) = 1 := by rw [hz01]; norm_num
    have htwiceZ : 2 * z 0 1 = 1 := by exact_mod_cast htwice
    omega

end MathlibExtTest.NumberTheory.CongruenceDoubleCoset

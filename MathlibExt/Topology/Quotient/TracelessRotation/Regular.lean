/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Quotient.TracelessRotation.Stabilizers
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The marked Klein four group on the distinct-spectrum stratum
-/

public noncomputable section
open Matrix Set Function Topology NNReal
namespace Topology.TracelessRotation

local notation "G" => specialOrthogonalGroup (Fin 3) ℝ
local notation "C₂" => Multiplicative (ZMod 2)

private def bit (i : C₂) : ℝ := if i.toAdd = 0 then 1 else -1

private lemma bit_square (i : C₂) : bit i*bit i = 1 := by unfold bit; split <;> norm_num
private lemma bit_mul (i j : C₂) : bit (i*j) = bit i*bit j := by
  obtain ⟨i,rfl⟩ := Multiplicative.ofAdd.surjective i
  obtain ⟨j,rfl⟩ := Multiplicative.ofAdd.surjective j
  fin_cases i <;> fin_cases j <;>
    first | change (1:ℝ) = 1*1; norm_num | change (-1:ℝ) = 1*(-1); norm_num |
      change (-1:ℝ) = (-1)*1; norm_num | change (1:ℝ) = (-1)*(-1); norm_num
private lemma bit_inj : Injective bit := by
  intro s t; obtain ⟨s,rfl⟩ := Multiplicative.ofAdd.surjective s
  obtain ⟨t,rfl⟩ := Multiplicative.ofAdd.surjective t
  fin_cases s <;> fin_cases t <;> first | intro _; rfl | change (1:ℝ) = -1 → _; norm_num |
    change (-1:ℝ) = 1 → _; norm_num

private def signed (p : C₂ × C₂) : G := by
  let a := bit p.1; let b := bit p.2
  have ha : a*a = 1 := bit_square _; have hb : b*b = 1 := bit_square _
  refine ⟨signs a b,(mem_orthogonalGroup_iff _ _).mpr ?_,?_⟩
  · rw [signs,diagonal_transpose,diagonal_mul_diagonal,diagonal_eq_one]; funext i
    fin_cases i <;> simp [ha,hb,mul_mul_mul_comm]
  · change (signs a b).det = 1; simp [signs,det_diagonal,Fin.prod_univ_three,mul_mul_mul_comm,ha,hb]

private lemma signed_mem (u : ℝ≥0 × ℝ≥0) (p : C₂ × C₂) :
    signed p ∈ MulAction.stabilizer G (sectionMatrix u) := by
  apply (mem_stabilizer ..).mpr
  change signs _ _ * Matrix.diagonal (levels u) = Matrix.diagonal (levels u) * signs _ _
  simp [signs,diagonal_mul_diagonal,mul_comm]

/-- **The interior rotation stabilizer is the Klein four group.**
For a trace-zero symmetric three-by-three matrix in its ordered eigenframe, strictly positive
consecutive gaps give a stabilizer isomorphic to $C_2\times C_2$. The two signs are the actions
on the first and second axes; their product is the sign on the third axis.

Source: Derived here for the isotropy groups posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §29, Problem 29.10x, printed p. 158.
-/
def klein_chart (u : ℝ≥0 × ℝ≥0) (a : 0 < u.1) (b : 0 < u.2) :
    (C₂ × C₂) ≃* MulAction.stabilizer G (sectionMatrix u) := by
  let f (p : C₂ × C₂) : MulAction.stabilizer G (sectionMatrix u) := ⟨signed p, signed_mem u p⟩
  have mul (p q : C₂ × C₂) : f (p*q) = f p * f q := by
    apply Subtype.ext; apply Subtype.ext
    change signs (bit (p.1*q.1)) (bit (p.2*q.2)) = signs _ _ * signs _ _
    rw [bit_mul,bit_mul]; unfold signs; rw [diagonal_mul_diagonal]
    congr 1; funext i; fin_cases i <;> simp [mul_mul_mul_comm]
  have one : f 1 = 1 := by
    apply Subtype.ext; apply Subtype.ext; change signs 1 1 = 1
    rw [signs,diagonal_eq_one]; funext i; fin_cases i <;> simp
  refine MulEquiv.ofBijective (⟨⟨f,one⟩,mul⟩ : _ →* _) ⟨?_,?_⟩
  · intro p q eq; apply Prod.ext
    · exact bit_inj (congrArg
        (fun z : MulAction.stabilizer G (sectionMatrix u) => z.val.val 0 0) eq)
    · exact bit_inj (congrArg
        (fun z : MulAction.stabilizer G (sectionMatrix u) => z.val.val 1 1) eq)
  · intro q; rcases (interior_signs u a b q.val).mp q.property with h|h|h|h
    all_goals first | exact ⟨(1,1),Subtype.ext (Subtype.ext h.symm)⟩ |
      exact ⟨(1,Multiplicative.ofAdd 1),Subtype.ext (Subtype.ext h.symm)⟩ |
      exact ⟨(Multiplicative.ofAdd 1,1),Subtype.ext (Subtype.ext h.symm)⟩ |
      exact ⟨(Multiplicative.ofAdd 1,Multiplicative.ofAdd 1),Subtype.ext (Subtype.ext h.symm)⟩

lemma klein_chart_apply (u : ℝ≥0 × ℝ≥0) (a : 0 < u.1) (b : 0 < u.2) (p : C₂ × C₂) :
    (klein_chart u a b p).val.val =
      signs (if p.1.toAdd = 0 then 1 else -1) (if p.2.toAdd = 0 then 1 else -1) := by rfl

end Topology.TracelessRotation

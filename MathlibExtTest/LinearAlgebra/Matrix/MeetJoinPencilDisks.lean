/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MeetJoinPencilDisks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A three-element lower set in the Boolean diamond

Removing the top element keeps a lower set but removes the join of the two atoms. The
function taking values $1,i,i,-1$ on the diamond gives a genuinely nonreal generalized
eigenvalue; the underlying meet matrix has a different ordinary eigenvalue on the same vector.
-/

open Finset IncidenceAlgebra Complex Matrix
namespace Matrix.MeetJoinPencil.Examples

private abbrev P := Bool × Bool
local instance : LocallyFiniteOrder Bool := Fintype.toLocallyFiniteOrder
private abbrev o : P := (false, false)
private abbrev u : P := (true, false)
private abbrev v : P := (false, true)
private abbrev S : Finset P := {o, u, v}
private abbrev O : S := ⟨o, by decide⟩
private abbrev U : S := ⟨u, by decide⟩
private abbrev V : S := ⟨v, by decide⟩
private lemma elems (i : S) : i = O ∨ i = U ∨ i = V := by decide +revert
private lemma allS : (univ : Finset S) = {O, U, V} := by decide
private lemma sumS (g : S → ℂ) : ∑ i, g i = g O + (g U + g V) := by
  rw [allS, sum_insert (by decide : O ∉ ({U, V} : Finset S)),
    sum_insert (by decide : U ∉ ({V} : Finset S)), sum_singleton]
private lemma lower : IsLowerSet (S : Set P) := by
  intro a b hab hb
  exact (by decide : ∀ a b : P, a ≤ b → b ∈ S → a ∈ S) _ _ hab hb
example : u ⊔ v ∉ S := by decide

private def f (a : P) : ℂ := (if a.1 then I else 1) * (if a.2 then I else 1)
private lemma nz (a : P) : f a ≠ 0 := by rcases a with ⟨a, b⟩; cases a <;> cases b <;> simp [f]
private lemma semi (a b : P) : f (a ⊓ b) * f (a ⊔ b) = f a * f b := by
  rcases a with ⟨a₁, a₂⟩; rcases b with ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> norm_num [f]

private noncomputable def w (i : S) : ℂ := ∑ a ∈ Icc ⊥ i.val, mu ℂ a i.val / f a
private lemma muOU : mu ℂ o u = -1 := by
  rw [mu_eq_neg_sum_Ico_of_ne (by decide : o ≠ u), show Ico o u = {o} by decide]; simp
private lemma muOV : mu ℂ o v = -1 := by
  rw [mu_eq_neg_sum_Ico_of_ne (by decide : o ≠ v), show Ico o v = {o} by decide]; simp
private lemma wo : w O = 1 := by
  rw [w, show Icc (⊥ : P) O.val = {o} by decide]; simp [f]
private lemma wu : w U = -1 - I := by
  rw [w, show Icc (⊥ : P) U.val = {o, u} by decide]; simp [muOU, f, sub_eq_add_neg]
private lemma wv : w V = -1 - I := by
  rw [w, show Icc (⊥ : P) V.val = {o, v} by decide]; simp [muOV, f, sub_eq_add_neg]
private lemma wn (i : S) : w i ≠ 0 := by
  rcases elems i with rfl | rfl | rfl
  · simp [wo]
  all_goals intro h; have he := congrArg Complex.re h; simp [wu, wv] at he

private def M : Matrix S S ℂ := fun i j ↦ f (i.val ⊓ j.val)
private def J : Matrix S S ℂ := fun i j ↦ f (i.val ⊔ j.val)
private def x (i : S) : ℂ := if i = U then 1 else if i = V then -1 else 0
private lemma hx : x ≠ 0 := fun h ↦ one_ne_zero (by simpa [x] using congrFun h U : (1 : ℂ) = 0)
private lemma jp : M *ᵥ x = I • (J *ᵥ x) := by
  ext i : 1
  rcases elems i with rfl | rfl | rfl <;>
    norm_num only [M, J, mulVec, dotProduct, sumS, Pi.smul_apply, smul_eq_mul]
  all_goals norm_num [x, f, mul_add]
  all_goals ring

private noncomputable def B : Matrix S S ℂ := fun i j ↦ (w i)⁻¹ * ∑ a : S, ∑ b : S,
  mu ℂ a.val i.val * mu ℂ b.val j.val / f (a.val ⊔ b.val)

-- A nonreal pencil eigenvalue really belongs to the spectrum of the Möbius matrix.
example : Module.End.HasEigenvalue (Matrix.toLin' B) I ∧
    ∃ i : S, I ∈ Metric.closedBall (B i i) (∑ j ∈ univ.erase i, ‖B i j‖) := by
  obtain ⟨hr, hd⟩ := generalized_eigenvalue_disks S lower f nz semi wn I
  exact ⟨hr.mp ⟨x, hx, jp⟩, hd ⟨x, hx, jp⟩⟩

private lemma muUO : mu ℂ u o = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le (by decide : ¬u ≤ o) _
private lemma muVO : mu ℂ v o = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le (by decide : ¬v ≤ o) _
private lemma muUV : mu ℂ u v = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le (by decide : ¬u ≤ v) _
private lemma muVU : mu ℂ v u = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le (by decide : ¬v ≤ u) _

private lemma first_row : B O O = 1 ∧ B O U = -1 - I ∧ B O V = -1 - I := by
  simp only [B, sumS, wo, inv_one, one_mul]
  norm_num [muUO, muVO, muUV, muVU, muOU, muOV, f, sub_eq_add_neg]

-- For the row at the bottom element the center is 1 and the radius is 2√2.
example : B O O = 1 ∧ (∑ j ∈ univ.erase O, ‖B O j‖) = 2 * Real.sqrt 2 := by
  obtain ⟨e₀, e₁, e₂⟩ := first_row
  refine ⟨e₀, ?_⟩
  rw [show (univ : Finset S).erase O = {U, V} by decide,
    sum_insert (by decide : U ∉ ({V} : Finset S)), sum_singleton, e₁, e₂]
  have hn : ‖(-1 - I : ℂ)‖ = Real.sqrt 2 := by
    rw [Complex.norm_def]; congr 1; norm_num [Complex.normSq_apply]
  rw [hn, two_mul]

private lemma wrong_ordinary : M *ᵥ x ≠ I • x := by
  intro h
  have he := congrFun h U
  norm_num only [M, mulVec, dotProduct, sumS, Pi.smul_apply, smul_eq_mul] at he
  norm_num [x, f] at he

end Matrix.MeetJoinPencil.Examples

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.TensorProduct.SubalgebraJoinBaseChange
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases

/-! The two polynomial axes supply a genuine mixed tensor element in the joint
range but not either separate range. The empty range over the larger coefficient
ring contains a coefficient that is not in the bottom subalgebra over the base. -/

noncomputable section

open scoped TensorProduct

namespace SubalgebraJoinBaseChangeTests

open Algebra.TensorProduct

private abbrev S := ℤ × ℤ
private abbrev A := MvPolynomial (Fin 2) ℤ
private abbrev B := S ⊗[ℤ] A
private abbrev X (i : Fin 2) : A := MvPolynomial.X i
private def axis (i : Fin 2) : Subalgebra ℤ A := Algebra.adjoin ℤ {X i}
private abbrev extended (P : Subalgebra ℤ A) : S ⊗[ℤ] P →ₐ[S] B :=
  map (AlgHom.id S S) P.val
private def mixed : B := (1 : S) ⊗ₜ[ℤ] (X 0 * X 1)

private def evalAt (args : Fin 2 → S) : B →ₐ[S] S :=
  lift (AlgHom.id S S) (MvPolynomial.aeval args) (fun _ _ ↦ Commute.all _ _)

private def alongAxis (i j : Fin 2) : S := if j = i then 1 else 0
private def ones (_ : Fin 2) : S := 1

private theorem agree_on_axis (i : Fin 2) :
    (evalAt (alongAxis i)).comp (extended (axis i)) = (evalAt ones).comp (extended (axis i)) := by
  have haxis : axis i ≤ AlgHom.equalizer (MvPolynomial.aeval (alongAxis i))
      (MvPolynomial.aeval ones) := by
    apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    change MvPolynomial.aeval (alongAxis i) (X i) = MvPolynomial.aeval ones (X i)
    simp [alongAxis, ones]
  apply Algebra.TensorProduct.ext'
  intro s x
  have hx : MvPolynomial.aeval (alongAxis i) (x : A) = MvPolynomial.aeval ones (x : A) :=
    (AlgHom.mem_equalizer _ _ _).1 (haxis x.property)
  simp only [AlgHom.comp_apply, map_tmul, AlgHom.id_apply, evalAt, lift_tmul]
  exact congrArg (s * ·) hx

private theorem mixed_not_mem_axis (i : Fin 2) : mixed ∉ (extended (axis i)).range := by
  rintro ⟨z, hz⟩
  have he := congrArg (fun f : S ⊗[ℤ] axis i →ₐ[S] S ↦ f z) (agree_on_axis i)
  change evalAt (alongAxis i) (extended (axis i) z) = evalAt ones (extended (axis i) z) at he
  change extended (axis i) z = mixed at hz
  rw [hz] at he
  have hi : alongAxis i 0 * alongAxis i 1 = 0 := by fin_cases i <;> decide
  have hzero : evalAt (alongAxis i) mixed = 0 := by simp [evalAt, mixed, hi]
  have hone : evalAt ones mixed = 1 := by simp [evalAt, mixed, ones]
  exact zero_ne_one (hzero.symm.trans (he.trans hone))

/-- The two coordinate variables have an actual product tensor in the joined range;
independent evaluations distinguish it from the range of either individual axis. -/
example : mixed ∈ (extended (⨆ i, axis i)).range ∧ ∀ i, mixed ∉ (extended (axis i)).range := by
  have h (i : Fin 2) : X i ∈ (⨆ j, axis j : Subalgebra ℤ A) :=
    le_iSup axis i (Algebra.subset_adjoin (Set.mem_singleton _))
  let P : Subalgebra ℤ A := ⨆ i, axis i
  let z : P := ⟨X 0 * X 1, P.mul_mem (h 0) (h 1)⟩
  exact ⟨⟨(1 : S) ⊗ₜ[ℤ] z, rfl⟩, mixed_not_mem_axis⟩

private def coefficient : S := (1, 0)

/-- The tensor of a larger coefficient with the unit of the empty join gives the
coefficient in the actual range. It is not a scalar from the original base. -/
example : algebraMap S B coefficient ∈ (extended (⨆ _ : Empty, (⊤ : Subalgebra ℤ A))).range ∧
    algebraMap S B coefficient ∉ (⊥ : Subalgebra ℤ B) := by
  refine ⟨⟨coefficient ⊗ₜ[ℤ] 1, rfl⟩, ?_⟩
  change algebraMap S B coefficient ∉ Set.range (algebraMap ℤ B)
  rintro ⟨r, hr⟩
  have he := congrArg (evalAt ones) hr
  have hr' := ((evalAt ones).restrictScalars ℤ).commutes r
  have hs := (evalAt ones).commutes coefficient
  have h : (r : S) = coefficient := hr'.symm.trans (he.trans hs)
  have ha : r = 1 := congrArg Prod.fst h
  have hb : r = 0 := congrArg Prod.snd h
  exact one_ne_zero (ha.symm.trans hb)

end SubalgebraJoinBaseChangeTests

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import MathlibExt.GroupTheory.ClassFunction
import Mathlib.LinearAlgebra.StdBasis

/-!
# Class sums and the center of a finite group algebra

An element of a group algebra is central precisely when its coefficients form a class
function. For a finite group, identify the center with the space of functions on the
conjugacy classes. The standard basis of that space then gives the class sums.

## References

* J. S. Milne, *Group Theory*, version 4.01, Proposition 7.38 and its proof, p. 114,
  and Remark 7.39. <https://www.jmilne.org/math/CourseNotes/GT.pdf>
-/

public section

open MathlibExt.GroupTheory.ClassFunctionWanted

namespace MonoidAlgebra

variable {k G : Type*} [Field k] [Group G]

/-- An element of a group algebra over a field is central if and only if its coefficient
function is constant on each conjugacy class. -/
theorem mem_center_iff_isClassFunction (w : MonoidAlgebra k G) :
    w ∈ Subalgebra.center k (MonoidAlgebra k G) ↔ IsClassFunction (w.coeff : G → k) := by
  rw [Subalgebra.mem_center_iff]
  constructor
  · intro hw a g
    have h := congrArg (fun v : MonoidAlgebra k G ↦ v.coeff (g * a)) (hw (single g 1))
    simpa only [coeff_single_mul_apply, coeff_mul_single_apply, one_mul, mul_one,
      inv_mul_cancel_left] using h.symm
  · intro hw u
    induction u using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_mul, mul_add, hx, hy]
    | single g c =>
      ext a
      simp only [coeff_single_mul_apply, coeff_mul_single_apply]
      have h : w.coeff (a * g⁻¹) = w.coeff (g⁻¹ * a) := by
        simpa only [mul_inv_cancel_left] using hw (g⁻¹ * a) g
      rw [h, mul_comm]

variable (k G)

private noncomputable def centerEquivClassFunctions [Finite G] :
    Subalgebra.center k (MonoidAlgebra k G) ≃ₗ[k] classFunctions G k := by
  let e : MonoidAlgebra k G ≃ₗ[k] (G → k) :=
    (coeffLinearEquiv k).trans (Finsupp.linearEquivFunOnFinite k k G)
  exact
    { toFun := fun w ↦ ⟨e w.1, (mem_center_iff_isClassFunction w.1).mp w.2⟩
      invFun := fun f ↦ ⟨e.symm f.1, (mem_center_iff_isClassFunction _).mpr
        (e.apply_symm_apply f.1 ▸ f.2)⟩
      left_inv := fun w ↦ Subtype.ext (e.symm_apply_apply w.1)
      right_inv := fun f ↦ Subtype.ext (e.apply_symm_apply f.1)
      map_add' := fun w v ↦ Subtype.ext (e.map_add w.1 v.1)
      map_smul' := fun r w ↦ Subtype.ext (e.map_smul r w.1) }

private theorem centerEquivClassFunctions_symm_coeff [Finite G] (f : classFunctions G k) :
    ((↑((centerEquivClassFunctions k G).symm f) : MonoidAlgebra k G).coeff : G → k) = f.1 :=
  congrArg Subtype.val ((centerEquivClassFunctions k G).apply_symm_apply f)

/-- The basis of the center of a finite group algebra whose vector at a conjugacy class
is the sum of all elements in that class. -/
noncomputable def classSumBasis [Finite G] :
    Module.Basis (ConjClasses G) k (Subalgebra.center k (MonoidAlgebra k G)) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (ConjClasses G) := Fintype.ofSurjective ConjClasses.mk ConjClasses.mk_surjective
  exact (Pi.basisFun k _).map ((centerEquivClassFunctions k G).trans
    (classFunctionsEquivConjClasses G k)).symm

open Classical in
/-- A class-sum basis vector has coefficient one at elements of its class and zero elsewhere. -/
theorem classSumBasis_coeff [Finite G] (C : ConjClasses G) (g : G) :
    (classSumBasis k G C : MonoidAlgebra k G).coeff g =
      if ConjClasses.mk g = C then 1 else 0 := by
  simp [classSumBasis, LinearEquiv.trans_symm, centerEquivClassFunctions_symm_coeff,
    Pi.basisFun_apply, Pi.single_apply, eq_comm]

open Classical in
/-- The basis vector of a conjugacy class is the sum of its elements in the group algebra. -/
theorem classSumBasis_eq_sum [Fintype G] (C : ConjClasses G) :
    (classSumBasis k G C : MonoidAlgebra k G) =
      ∑ g ∈ Finset.univ.filter (fun g : G ↦ ConjClasses.mk g = C), of k G g := by
  ext g
  simp [classSumBasis_coeff, of_apply, Finsupp.single_apply, eq_comm]

/-- The dimension of the center of a finite group algebra is the number of conjugacy classes. -/
theorem finrank_center_eq_card_conjClasses [Finite G] :
    Module.finrank k (Subalgebra.center k (MonoidAlgebra k G)) = Nat.card (ConjClasses G) := by
  let _ : Fintype G := Fintype.ofFinite G
  exact (centerEquivClassFunctions k G).finrank_eq.trans
    (finrank_classFunctions_eq_card_conjClasses G k)

end MonoidAlgebra

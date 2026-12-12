/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.TensorProduct.FunctionEvaluation
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Separating finitely many points by unit differences

A subalgebra of scalar functions on a finite type is the whole algebra if it
separates each pair of distinct points by a unit difference. Normalizing one
factor for every other point and multiplying gives a singleton indicator.
-/

@[expose] public noncomputable section

open scoped TensorProduct

namespace Subalgebra

variable {R X : Type*} [CommRing R] (S : Subalgebra R (X → R))

private theorem normalized_factor {x y : X} (f : S) (h : IsUnit (f.val x - f.val y)) :
    ∃ g : S, g.val x = 1 ∧ g.val y = 0 := by
  obtain ⟨u, hu⟩ := h
  let g := algebraMap R S (↑u⁻¹ : R) * (f - algebraMap R S (f.val y))
  refine ⟨g, ?_, ?_⟩
  · change (↑u⁻¹ : R) * (f.val x - f.val y) = 1
    rw [← hu, Units.inv_mul]
  · change (↑u⁻¹ : R) * (f.val y - f.val y) = 0
    rw [sub_self, mul_zero]

/-- On a finite point type, a scalar function subalgebra equals the full function algebra
exactly when each distinct pair admits a function with unit value difference. -/
theorem eq_top_iff_unit_difference [Finite X] :
    S = ⊤ ↔ ∀ x y : X, x ≠ y → ∃ f : S, IsUnit (f.val x - f.val y) := by
  classical
  constructor
  · rintro rfl x y hxy
    exact ⟨⟨fun z ↦ if x = z then 1 else 0, trivial⟩, by simp [hxy]⟩
  · intro h
    let _ := Fintype.ofFinite X
    have hindicator (x : X) : ∃ e : S, ∀ z, e.val z = if x = z then 1 else 0 := by
      have hf (y : X) : ∃ b : S, b.val x = 1 ∧ (x ≠ y → b.val y = 0) := by
        by_cases hxy : x = y
        · exact ⟨1, rfl, fun hne ↦ (hne hxy).elim⟩
        · obtain ⟨b, hunit⟩ := h x y hxy
          obtain ⟨c, hx, hy⟩ := S.normalized_factor b hunit
          exact ⟨c, hx, fun _ ↦ hy⟩
      choose b hx hy using hf
      refine ⟨∏ y, b y, fun z ↦ ?_⟩
      let ev := (Pi.evalAlgHom R (fun _ : X ↦ R) z).comp S.val
      change ev (∏ y, b y) = _
      rw [map_prod]
      by_cases hxz : x = z
      · subst z
        rw [ite_eq_left rfl]
        exact Finset.prod_eq_one fun y _ ↦ hx y
      · rw [ite_eq_right hxz]
        exact Finset.prod_eq_zero (Finset.mem_univ z) (hy z hxz)
    choose e he using hindicator
    refine eq_top_iff.mpr fun f _ ↦ ?_
    let lift : S := ∑ x, algebraMap R S (f x) * e x
    have hl : lift.val = f := by
      funext z
      let ev := (Pi.evalAlgHom R (fun _ : X ↦ R) z).comp S.val
      change ev (∑ x, algebraMap R S (f x) * e x) = f z
      rw [map_sum]
      calc
        _ = ∑ x, if x = z then f x else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply]
          change f x * (e x).val z = _
          rw [he x z]
          simp [mul_ite]
        _ = f z := by simp
    exact hl ▸ lift.property

/-- Unit-difference separation on a finite point type makes the actual simultaneous tensor
evaluation bijective for any coefficient algebra. -/
theorem tensorEvalPi_bijective_of_unit_difference [Finite X]
    (h : ∀ x y : X, x ≠ y → ∃ f : S, IsUnit (f.val x - f.val y))
    (B : Type*) [Semiring B] [Algebra R B] : Function.Bijective (S.tensorEvalPi B) := by
  classical
  have ht := (S.eq_top_iff_unit_difference).2 h
  subst S
  let _ := Fintype.ofFinite X
  let e := ((Subalgebra.topEquiv (R := R) (A := X → R)).toLinearEquiv.rTensor B) ≪≫ₗ
    TensorProduct.comm R (X → R) B ≪≫ₗ (Algebra.TensorProduct.piScalarRight R R B X).toLinearEquiv
  have he : ((⊤ : Subalgebra R (X → R)).tensorEvalPi B).toLinearMap = e.toLinearMap := by
    apply TensorProduct.ext'
    intro s b
    funext x
    change s.val x • b = s.val x • b
    rfl
  change Function.Bijective (((⊤ : Subalgebra R (X → R)).tensorEvalPi B).toLinearMap)
  rw [he]
  exact e.bijective

end Subalgebra

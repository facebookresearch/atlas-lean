/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Sphere.FreeActions
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! # Checking freeness, parity, and the zero-dimensional sphere -/

open CategoryTheory AlgebraicTopology

private abbrev S (n : ℕ) := ↥(TopCat.sphere.{0} n)
private abbrev C₃ := Multiplicative (ZMod 3)

-- On S⁰ the generator interchanges the two points, rather than fixing either component.
example (x : S 0) : sphereZeroHomeoBool
    (sphereAntipodalAction 0 (Multiplicative.ofAdd (1 : ZMod 2)) x) = !sphereZeroHomeoBool x := by
  change sphereZeroHomeoBool ((if Multiplicative.ofAdd (1 : ZMod 2) = 1 then 1
    else sphereAntipodalHomeo 0) x) = _
  rw [ite_eq_right (by decide)]
  exact sphereZeroHomeoBool_antipodal x

-- It is the generator itself that fixes a point for every C₃-action on S².
example (ρ : C₃ →* (S 2 ≃ₜ S 2)) : ∃ x, ρ (Multiplicative.ofAdd (1 : ZMod 3)) x = x := by
  let a : C₃ := Multiplicative.ofAdd 1
  let f : TopCat.sphere.{0} 2 ⟶ TopCat.sphere.{0} 2 := (TopCat.isoOfHomeo (ρ a)).hom
  by_contra h
  have hn : ∀ x, f x ≠ x := fun x hx => h ⟨x, hx⟩
  obtain ⟨x, hx⟩ := exists_fixedPoint_comp_of_even_sphere (by decide : Even 2) f f hn hn
  have h₃ : a * (a * a) = 1 := by decide
  have cube : ρ a (ρ a (ρ a x)) = x := by
    have w : ρ a * (ρ a * ρ a) = 1 := by rw [← map_mul, ← map_mul, h₃, map_one]
    exact congrArg (fun t : S 2 ≃ₜ S 2 => t x) w
  exact hn x ((congrArg (ρ a) hx).symm.trans cube)

-- No finiteness hypothesis is available for this group, and none is needed in the theorem.
example (ρ : Multiplicative ℤ →* (S 4 ≃ₜ S 4)) : ∃ g ≠ 1, ∃ x, ρ g x = x := by
  by_contra! h
  have e := card_eq_two_of_free_even_sphere_action (by decide : Even 4) ρ h
  rw [Nat.card_eq_zero_of_infinite] at e
  omega

private noncomputable def circleCoord : S 1 ≃ₜ Circle := by
  let e := Complex.orthonormalBasisOneI.repr.symm
  refine Homeomorph.ulift.trans (e.toHomeomorph.subtype fun x => ?_)
  change x ∈ Metric.sphere 0 1 ↔ e x ∈ Metric.sphere 0 1
  simp only [mem_sphere_zero_iff_norm, e.norm_map]

-- Parity matters: the very group ruled out on S² acts freely on S¹ by rotations.
example : ∃ ρ : C₃ →* (S 1 ≃ₜ S 1), ∀ a : C₃, a ≠ 1 → ∀ x, ρ a x ≠ x := by
  let e := circleCoord
  let rot (u : Circle) := (e.trans (Homeomorph.mulLeft u)).trans e.symm
  let χ : C₃ →* Circle := ZMod.toCircle.toMonoidHom
  have hr (u : Circle) (x : S 1) : e (rot u x) = u * e x := e.apply_symm_apply _
  let ρ : C₃ →* (S 1 ≃ₜ S 1) :=
    { toFun a := rot (χ a)
      map_one' := Homeomorph.ext fun x => e.injective (by rw [hr, map_one, one_mul]; rfl)
      map_mul' a b := Homeomorph.ext fun x => e.injective (by
        change e (rot (χ (a * b)) x) = e (rot (χ a) (rot (χ b) x))
        rw [hr, hr, hr, map_mul, mul_assoc]) }
  refine ⟨ρ, fun a ha x hx => ha ?_⟩
  have heq : χ a * e x = 1 * e x := (hr _ x).symm.trans ((congrArg e hx).trans (one_mul _).symm)
  have hinj : Function.Injective χ := ZMod.injective_toCircle.comp Multiplicative.toAdd.injective
  exact hinj ((mul_right_cancel heq).trans χ.map_one.symm)

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.RamificationInertia.MaximalUnramified

/-!
# Towers of finite unramified intermediate fields

Let `A` be a commutative ring and `Ω / K` a field extension such that the map `A → Ω` factors
as `A → K → Ω`. Let `E` be an intermediate field of `Ω / K` that is finite unramified relative to
`A` (`IntermediateField.IsFiniteUnramified`), with integral closure `𝒪_E` of `A` in `E`, and `F`
an intermediate field of `Ω / E` that is finite unramified relative to `𝒪_E`. Then `F`, viewed as
an intermediate field of `Ω / K`, is finite unramified relative to `A`
(`IntermediateField.IsFiniteUnramified.restrictScalars`).

`F / K` is finite as a tower of finite extensions. As `𝒪_E` is integral over `A`, an element of
`F` is integral over `A` exactly when it is integral over `𝒪_E`, so the integral closure of `𝒪_E`
in `F` maps onto that of `A`; the former is formally unramified over `A` by Mathlib's
`Algebra.FormallyUnramified.comp`, hence so is the latter
(`Algebra.FormallyUnramified.of_surjective`).

## Main results

* `IntermediateField.IsFiniteUnramified.restrictScalars`.

## References

* J. S. Milne, *Algebraic Number Theory* (v3.08): footnote 10, p. 127; Remark 2.33(b), p. 36.
-/

@[expose] public section

namespace IntermediateField

variable {A K Ω : Type*} [CommRing A] [Field K] [Field Ω] [Algebra A K] [Algebra K Ω]
  [Algebra A Ω] [IsScalarTower A K Ω]

private theorem coe_algebraMap_tower (E : IntermediateField K Ω) (a : A) :
    ((algebraMap A E a : E) : Ω) = algebraMap A Ω a := by
  rw [IsScalarTower.algebraMap_apply A K E, IsScalarTower.algebraMap_apply A K Ω]
  rfl

-- A finite extension of a finite intermediate field is finite over the base field.
private theorem finiteDimensional_restrictScalars_of_tower {E : IntermediateField K Ω}
    {F : IntermediateField E Ω} [FiniteDimensional K E] [FiniteDimensional E F] :
    FiniteDimensional K (F.restrictScalars K) := by
  have : FiniteDimensional K F := Module.Finite.trans E F
  let e : F.restrictScalars K ≃ₗ[K] F :=
    { toFun := fun x => ⟨x, (mem_restrictScalars K).mp x.2⟩
      invFun := fun y => ⟨y, (mem_restrictScalars K).mpr y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun k x => Subtype.ext (by simp)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact LinearEquiv.finiteDimensional e.symm

/-- **Towers of finite unramified extensions.** Let $A$ be a commutative ring and $\Omega/K$ a
field extension such that the map $A \to \Omega$ factors as $A \to K \to \Omega$. Let $E$ be an
intermediate field of $\Omega/K$ that is finite unramified relative to $A$, with integral closure
$\mathcal{O}_E$ of $A$ in $E$, and let $F$ be an intermediate field of $\Omega/E$ that is finite
unramified relative to $\mathcal{O}_E$. Then $F$, as an intermediate field of $\Omega/K$, is
finite unramified relative to $A$. -/
theorem IsFiniteUnramified.restrictScalars {E : IntermediateField K Ω}
    (hE : IsFiniteUnramified A E) {F : IntermediateField E Ω}
    (hF : IsFiniteUnramified (integralClosure A E) F) :
    IsFiniteUnramified A (F.restrictScalars K) := by
  have : FiniteDimensional K E := hE.1
  have : FiniteDimensional E F := hF.1
  refine ⟨finiteDimensional_restrictScalars_of_tower, ?_⟩
  -- `A → 𝒪_E → 𝒪`, with `𝒪` the integral closure of `𝒪_E` in `F`.
  let _ : Algebra A (integralClosure (integralClosure A E) F) :=
    ((algebraMap (integralClosure A E) (integralClosure (integralClosure A E) F)).comp
      (algebraMap A (integralClosure A E))).toAlgebra
  have : IsScalarTower A (integralClosure A E) (integralClosure (integralClosure A E) F) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.FormallyUnramified A (integralClosure A E) := hE.2
  have : Algebra.FormallyUnramified (integralClosure A E)
      (integralClosure (integralClosure A E) F) := hF.2
  have : Algebra.FormallyUnramified A (integralClosure (integralClosure A E) F) :=
    Algebra.FormallyUnramified.comp A (integralClosure A E) _
  have : IsScalarTower A (integralClosure A E) Ω :=
    IsScalarTower.of_algebraMap_eq fun a => (coe_algebraMap_tower E a).symm
  -- Integrality over `𝒪_E` and over `A` agree, for elements of `F`.
  let ιF : F →ₐ[integralClosure A E] Ω := F.val.restrictScalars (integralClosure A E)
  let ιF' : F.restrictScalars K →ₐ[A] Ω := (F.restrictScalars K).val.restrictScalars A
  have hint (y : integralClosure (integralClosure A E) F) :
      IsIntegral A (⟨((y : F) : Ω), (mem_restrictScalars K).mpr (y : F).2⟩ :
        F.restrictScalars K) := by
    rw [← isIntegral_algHom_iff ιF' Subtype.val_injective]
    exact isIntegral_trans (R := A) (A := integralClosure A E) _
      ((show IsIntegral (integralClosure A E) (y : F) from y.2).map ιF)
  let θ : integralClosure (integralClosure A E) F →ₐ[A]
      integralClosure A (F.restrictScalars K) :=
    { toFun := fun y => ⟨_, hint y⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun a => Subtype.ext <| Subtype.ext <| by
        change algebraMap (integralClosure A E) Ω (algebraMap A (integralClosure A E) a) =
          ((algebraMap A (F.restrictScalars K) a : F.restrictScalars K) : Ω)
        rw [coe_algebraMap_tower, ← IsScalarTower.algebraMap_apply] }
  have hsurj : Function.Surjective θ := fun z => by
    have hz : ((z : F.restrictScalars K) : Ω) ∈ F :=
      (mem_restrictScalars K).mp (z : F.restrictScalars K).2
    have hzA : IsIntegral A ((z : F.restrictScalars K) : Ω) :=
      (show IsIntegral A (z : F.restrictScalars K) from z.2).map ιF'
    have hzO : IsIntegral (integralClosure A E) (⟨_, hz⟩ : F) := by
      rw [← isIntegral_algHom_iff ιF Subtype.val_injective]
      exact hzA.tower_top
    exact ⟨⟨⟨_, hz⟩, hzO⟩, rfl⟩
  exact Algebra.FormallyUnramified.of_surjective (R := A)
    (A := integralClosure (integralClosure A E) F)
    (B := integralClosure A (F.restrictScalars K)) θ hsurj

end IntermediateField

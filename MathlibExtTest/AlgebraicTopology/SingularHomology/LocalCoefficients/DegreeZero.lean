/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.LocalCoefficients.DegreeZero
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

noncomputable section

open CategoryTheory Limits AddCommGrpCat LocalCoefficientSystem.ZerothHomology
open Representation (Coinvariants)

private abbrev T := TopCat.of (AddCircle (1 : ℝ))
private abbrev Z := AddCommGrpCat.of ℤ
private abbrev W := Multiplicative ℤ
private def winding := (LocalCoefficientSystem.basedLoopsEquivalence (0 : T)).symm.trans
  (AddCircle.windingNumberIso (0 : T)).toSingleObjEquiv

private abbrev signs : SingleObj W ⥤ AddCommGrpCat.{0} where
  obj _ := Z
  map k := ofHom ((Int.negOnePow (Multiplicative.toAdd k) : ℤ) • AddMonoidHom.id ℤ)
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro v
    change (Int.negOnePow 0 : ℤ) • v = v
    simp
  map_comp k l := by
    apply ConcreteCategory.hom_ext
    intro v
    change (Int.negOnePow (@Multiplicative.toAdd ℤ l + @Multiplicative.toAdd ℤ k) : ℤ) • v =
      (Int.negOnePow (@Multiplicative.toAdd ℤ l) : ℤ) •
        ((Int.negOnePow (@Multiplicative.toAdd ℤ k) : ℤ) • v)
    rw [Int.negOnePow_add, Units.val_mul, mul_smul]

private abbrev signSystem : LocalCoefficientSystem T := winding.functor ⋙ signs
private abbrev rho := monodromyRep signSystem (0 : T)

-- Odd winding negates the fiber. Its coinvariant relations span exactly the even integers.
private lemma signKernel :
    (Coinvariants.ker rho).toAddSubgroup = AddSubgroup.zmultiples (2 : ℤ) := by
  let N : Submodule ℤ ℤ := Coinvariants.ker rho
  apply le_antisymm
  · change N ≤ (AddSubgroup.zmultiples (2 : ℤ)).toIntSubmodule
    apply Submodule.span_le.mpr
    rintro v ⟨⟨g, a⟩, rfl⟩
    let k : W := winding.functor.map g.asHom
    let t := Int.negOnePow k.toAdd
    let z : ℤ := a
    change (t : ℤ) • z - z ∈ AddSubgroup.zmultiples (2 : ℤ)
    rcases Int.units_eq_one_or t with h | h
    · rw [h]; simp
    · rw [h]; refine ⟨-z, ?_⟩; change (-z) * 2 = (-1 : ℤ) * z - z
      ring
  · apply AddSubgroup.zmultiples_le.mpr
    let x := FundamentalGroupoid.mk (0 : T)
    obtain ⟨f, hf⟩ := winding.functor.map_surjective (X := x) (Y := x)
      (show winding.functor.obj x ⟶ winding.functor.obj x from Multiplicative.ofAdd (1 : ℤ))
    let g := FundamentalGroup.fromArrow f
    have h := Coinvariants.sub_mem_ker (ρ := rho) g (-1 : ℤ)
    change (Int.negOnePow (Multiplicative.toAdd (winding.functor.map f)) : ℤ) •
      (-1 : ℤ) - (-1) ∈ N at h
    rw [hf] at h
    exact h

private def signH₀Iso : signSystem.singularChainComplex.homology 0 ≃+ ZMod 2 :=
  (coinvariantsIso signSystem (0 : T)).addCommGroupIsoToAddEquiv.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (G := ℤ) signKernel).trans
      (Int.quotientZMultiplesEquivZMod 2))

-- The residue is normalized on the actual zero-simplex, not only on cardinalities.
example (v : ℤ) : signH₀Iso (pointClass signSystem (0 : T) v) = (v : ZMod 2) := by
  have h := ConcreteCategory.congr_hom (pointClass_coinvariantsIso signSystem (0 : T)) v
  let q := QuotientAddGroup.quotientAddEquivOfEq (G := ℤ) signKernel
  change Int.quotientZMultiplesEquivZMod 2 (q ((coinvariantsIso signSystem (0 : T)).hom _)) = _
  exact congrArg (fun w : ℤ ⧸ (Coinvariants.ker rho).toAddSubgroup ↦
    Int.quotientZMultiplesEquivZMod 2 (q w)) h

-- Local coefficients at different components are not identified by the colimit description.
private abbrev B := TopCat.of Bool
private abbrev constantSystem : LocalCoefficientSystem B := LocalCoefficientSystem.constant Z
private def detector : Cocone constantSystem where
  pt := Z
  ι := { app := fun x ↦ if x.as = true then 𝟙 Z else 0
         naturality := fun {x y} f ↦ by
           obtain ⟨p⟩ := f
           have h : x.as = y.as := by
             have := IsPreconnected.subsingleton (isConnected_range p.continuous).isPreconnected
             exact p.source.symm.trans ((this ⟨0,rfl⟩ ⟨1,rfl⟩).trans p.target)
           change 𝟙 Z ≫ _ = _ ≫ 𝟙 Z
           rw [Category.id_comp, Category.comp_id, h] }

example : pointClass constantSystem true (1 : ℤ) ≠ pointClass constantSystem false (1 : ℤ) := by
  intro h
  let f := colimit.desc constantSystem detector
  let proj := (colimitIso constantSystem).hom ≫ f
  have read (x : B) : pointClass constantSystem x ≫ proj = detector.ι.app ⟨x⟩ := by
    rw [show pointClass constantSystem x ≫ proj = _ from
      (Category.assoc _ _ _).symm, pointClass_colimitIso]
    exact colimit.ι_desc ..
  have inconsistent := (ConcreteCategory.congr_hom (read true) (1 : ℤ)).symm.trans
    ((congrArg proj h).trans (ConcreteCategory.congr_hom (read false) (1 : ℤ)))
  have h10 : (1 : ℤ) = 0 := inconsistent
  exact one_ne_zero h10

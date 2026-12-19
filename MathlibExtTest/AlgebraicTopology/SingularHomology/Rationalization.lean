/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.Rationalization
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.LinearAlgebra.Dimension.Constructions

open CategoryTheory AlgebraicTopology AlgebraicTopology.RationalHomology Cardinal
open scoped TensorProduct DirectSum

noncomputable section

private abbrev integral (n : ℕ) :=
  (singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) n).obj (ModuleCat.of ℤ ℤ)
private abbrev rational (n : ℕ) :=
  (singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)

-- Naturality is for the actual homology maps; it calculates the image of every pure tensor.
example (n : ℕ) {X Y : TopCat.{0}} (f : X ⟶ Y) (r : ℚ) (x : (integral n).obj X) :
    ((rationalizationIso n).app Y).hom.hom (r ⊗ₜ[ℤ] ((integral n).map f).hom x) =
      ((rational n).map f).hom (((rationalizationIso n).app X).hom.hom (r ⊗ₜ[ℤ] x)) :=
  ConcreteCategory.congr_hom ((rationalizationIso n).hom.naturality f) (r ⊗ₜ[ℤ] x)

-- Countably many components: this rank statement cannot be tested by natural-valued finrank.
private lemma discreteNatRank : Module.rank ℚ ((rational 0).obj (TopCat.of ℕ)) = ℵ₀ := by
  classical
  let X := TopCat.of ℕ
  let M := ModuleCat.of ℤ ℤ
  let e := X.singularHomology₀Iso M ≪≫
    ModuleCat.coprodIsoDirectSum (fun _ : ZerothHomotopy X ↦ M)
  have h : Function.Bijective (ZerothHomotopy.mk (X := ℕ)) := by
    refine ⟨fun a b h ↦ ?_, Quotient.mk_surjective⟩
    obtain ⟨p⟩ := (Quotient.exact h : Joined a b)
    exact p.source.symm.trans ((p.continuous.isConst_of_preconnectedSpace 0 1).trans p.target)
  rw [RationalHomology.rank_eq]
  change Module.rank ℤ ((integral 0).obj X) = _
  rw [e.toLinearEquiv.rank_eq]
  change Module.rank ℤ (⨁ _ : ZerothHomotopy ℕ, ℤ) = _
  rw [rank_directSum]
  simpa using (Cardinal.mk_congr (Equiv.ofBijective _ h)).symm

-- Collapse all the discrete components to a point. Its integral kernel is not torsion,
-- while the integral cokernel is torsion; the two rational tests cannot be interchanged.
example :
    let f := TopCat.ofHom (ContinuousMap.const ℕ ())
    let g := ((integral 0).map f).hom
    ¬ IsAddTorsion g.ker ∧ IsAddTorsion ((integral 0).obj (TopCat.of Unit) ⧸ g.range) := by
  let Y := TopCat.of Unit
  have : PathConnectedSpace Y := ⟨⟨()⟩, fun x y ↦ by cases x; cases y; exact Joined.refl _⟩
  let f := TopCat.ofHom (ContinuousMap.const ℕ ())
  let s := TopCat.ofHom (ContinuousMap.const Unit (0 : ℕ))
  have split : s ≫ f = 𝟙 Y := rfl
  obtain ⟨hi, he⟩ := map_injective_surjective_iff 0 f
  constructor
  · intro h
    have hr := ((rational 0).map f).hom.rank_le_of_injective (hi.mpr h)
    have hY : Module.rank ℚ ((rational 0).obj Y) = 1 :=
      (asIso (Y.singularHomology₀ε (ModuleCat.of ℚ ℚ))).toLinearEquiv.rank_eq.trans
        (Module.rank_self ℚ)
    exact one_lt_aleph0.not_ge (discreteNatRank ▸ hY ▸ hr)
  · apply he.mp
    intro z
    refine ⟨((rational 0).map s).hom z, ?_⟩
    have hh := (rational 0).map_comp s f
    rw [split, (rational 0).map_id] at hh
    exact ConcreteCategory.congr_hom hh.symm z

end

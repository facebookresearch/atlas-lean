/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SingularHomology.CapProduct

/-! # Tests for the induced singular cap product -/

open CategoryTheory Opposite HomologicalComplex AlgebraicTopology SingularCap
open scoped Simplicial

universe u

variable {X : TopCat.{u}} {R : Type u} [CommRing R]

local notation "S" => TopCat.toSSet.obj X
local notation "A" => ModuleCat.of R R
local notation "C" => SSet.chainComplex S A
local notation "D" => Functor.obj (linearHomCochainComplexFunctor R (ModuleCat R) A) (op C)

private noncomputable abbrev gen {n : ℕ} (s : S _⦋n⦌) := ((S).ιChainComplex (R := A) s).hom 1

-- Capping by a zero-cocycle that evaluates to one at every vertex fixes the class of a one-cycle.
example (z : (C).cycles 1) (a : (D).cycles 0)
    (h : ∀ v : S _⦋0⦌, (show (C).X 0 ⟶ A from ((D).iCycles 0).hom a).hom (gen v) = 1) :
    homologyCap X R 0 1 (((C).homologyπ 1).hom z) (((D).homologyπ 0).hom a) =
      ((C).homologyπ 1).hom z := by
  let b : (C).X 0 ⟶ A := ((D).iCycles 0).hom a
  have hb : cap b 1 1 rfl = 𝟙 ((C).X 1) := by
    apply SSet.chainComplex_hom_ext (X := S) (R := A)
    intro σ
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    have hv := cap_apply_simplex b (show 0 + 1 = 1 by rfl) σ
    change (cap b 1 1 rfl).hom (gen σ) = gen σ
    change (cap b 1 1 rfl).hom (gen σ) = b.hom (gen (AlexanderWhitney.frontFace S
      (show 0 + 1 = 1 by rfl) σ)) • gen (R := R) (AlexanderWhitney.backFace S
        (show 0 + 1 = 1 by rfl) σ) at hv
    rw [show ∀ v : S _⦋0⦌, b.hom (gen v) = 1 from h, one_smul] at hv
    simp only [AlexanderWhitney.backFace, SimplicialObject.δ₀Iter_zero] at hv
    exact hv
  obtain ⟨w, hw, hclass⟩ := homologyCap_representative (p := 0) (q := 1) z a
  have e : w = z := by
    apply (ModuleCat.mono_iff_injective (f := (C).iCycles 1)).mp inferInstance
    change ((C).iCycles 1).hom w = (cap b 1 1 rfl).hom (((C).iCycles 1).hom z) at hw
    rw [hb] at hw
    exact hw
  rw [← hclass, e]

-- The difference 1 − 2 is degree −1, not degree zero.
example (x : (C).homology 1) (a : (D).homology 2) :
    homologyCapOfDegree X R 2 1 (-1) (by decide) x a = 0 := by
  have h := homologyCapOfDegree_of_lt (X := X) (R := R) (k := 1) (p := 2) (by decide)
  exact congrArg (fun f : (C).homology 1 →ₗ[R] (D).homology 2 →ₗ[R]
    (singularHomologyIntFunctor (ModuleCat R) A (-1)).obj X => f x a) h

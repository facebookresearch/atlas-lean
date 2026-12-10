/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.FiniteEtaleFibreFunctor

/-! # Tests for the geometric fibre functor with values in finite sets -/

noncomputable section

open CategoryTheory AlgebraicGeometry MathlibExt.AlgebraicGeometry.EtaleFibreFrobenius

universe u

variable {X : Scheme.{u}} {K : Type u} [Field K] (x : Spec (.of K) ⟶ X)

-- The point `Spec K` itself has exactly the finitely many sections of its identity.
example : Finite {t : Spec (.of K) ⟶ Spec (.of K) // t ≫ 𝟙 _ = 𝟙 _} :=
  IsFinite.finite_sections (𝟙 _)

-- A fibre can be enumerated by a `Fintype` instance.
example (Y : FiniteEtaleOver X) : Fintype (geometricFibre x Y) :=
  have := finite_geometricFibre x Y
  Fintype.ofFinite _

-- The finite set attached to `Y` is literally the set of lifts of `x`, and morphisms act by
-- composition.
example (Y : FiniteEtaleOver X) : ((fintypeFibreFunctor x).obj Y).obj = geometricFibre x Y :=
  rfl

example {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z) (s : geometricFibre x Y) :
    (FintypeCat.incl.map ((fintypeFibreFunctor x).map f) s).1 = s.1 ≫ f.left :=
  rfl

example {Y Z : FiniteEtaleOver X} (f : Y ⟶ Z) :
    FintypeCat.incl.map ((fintypeFibreFunctor x).map f) = (fibreFunctor x).map f :=
  rfl

-- The equation of functors, used by rewriting.
example (Y : FiniteEtaleOver X) :
    (fintypeFibreFunctor x ⋙ FintypeCat.incl).obj Y = (fibreFunctor x).obj Y := by
  rw [fintypeFibreFunctor_comp_incl]

-- Over an algebraically closed field, the comparison with the arithmetic fundamental group acts
-- on each lift as the original automorphism.
example [IsAlgClosed K] (σ : Aut (fintypeFibreFunctor x)) (Y : FiniteEtaleOver X)
    (s : geometricFibre x Y) :
    (autFintypeFibreFunctorContinuousMulEquiv x σ).asIso.hom.app Y s = σ.asIso.hom.app Y s := by
  rw [autFintypeFibreFunctorContinuousMulEquiv_apply_asIso_hom_app]
  rfl

example [IsAlgClosed K] :
    Continuous (autFintypeFibreFunctorContinuousMulEquiv x).symm :=
  (autFintypeFibreFunctorContinuousMulEquiv x).symm.continuous

-- The bundled statement gives an isomorphism acting on each lift as the original automorphism.
example [IsAlgClosed K] (σ : Aut (fintypeFibreFunctor x)) (Y : FiniteEtaleOver X)
    (s : geometricFibre x Y) :
    ∃ e : Aut (fintypeFibreFunctor x) ≃ₜ* ArithmeticFundamentalGroup x,
      (e σ).asIso.hom.app Y s = σ.asIso.hom.app Y s := by
  obtain ⟨e, he⟩ := exists_continuousMulEquiv_autFintypeFibreFunctor x
  exact ⟨e, by rw [he]; rfl⟩

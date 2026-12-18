/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.IdentityDifferentialTestComplex
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Data.Int.Init

/-!
# Reconstructing coefficients from their actual cochain action

A natural transformation between the cochain readers of two zero-preserving functors
comes from a unique natural transformation between the original functors. Unbounded
identity-differential tests recover each component and connect all integer degrees.

This concerns transformations between readers. No fullness or faithfulness assumption
on either original functor, zero object, product, or shift-compatibility input is used.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

universe uC vC uD vD

namespace CategoryTheory.NatTrans

variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
  {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  {F G : C ⥤ D} [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms]

/-- Let independently universe-indexed `C,D` be categories with zero morphisms,
`F,G : C ⥤ D` preserve zero morphisms, and `H_F,H_G` be their actual cochain readers
on integer-indexed complexes. For an actual `θ : H_F ⟶ H_G`, the underlying coefficient
is constructed by
\(\tau_X=(\theta_{D_0(X)})^0:F(X)\to G(X)\).
Here `D₀(X)` is the unbounded test with every term `X` and only its degree-zero
differential equal to the identity. Naturality follows from its actual test functor.

Source: constructed here from the original cochain coefficient and test functor. -/
def cochainCoefficient
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ)) : F ⟶ G where
  app X := (θ.app (identityDifferentialTestComplex 0 X)).f 0
  naturality := by
    intro X Y f
    have h := congrArg
      (fun a : (F.mapHomologicalComplex (.up ℤ)).obj (identityDifferentialTestComplex 0 X) ⟶
          (G.mapHomologicalComplex (.up ℤ)).obj (identityDifferentialTestComplex 0 Y) => a.f 0)
      (θ.naturality ((identityDifferentialTestFunctor 0).map f))
    change F.map f ≫ (θ.app (identityDifferentialTestComplex 0 Y)).f 0 =
      (θ.app (identityDifferentialTestComplex 0 X)).f 0 ≫ G.map f at h
    exact h

@[simp]
theorem cochainCoefficient_app
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ)) (X : C) :
    (cochainCoefficient θ).app X = (θ.app (identityDifferentialTestComplex 0 X)).f 0 := rfl

private theorem cochainCoefficient_test_neighbor
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ))
    (X : C) (q : ℤ) :
    (θ.app (identityDifferentialTestComplex q X)).f q =
      (θ.app (identityDifferentialTestComplex (q + 1) X)).f (q + 1) := by
  have hcomm := (θ.app (identityDifferentialTestComplex q X)).comm q (q + 1)
  change (θ.app (identityDifferentialTestComplex q X)).f q ≫
      G.map ((identityDifferentialTestComplex q X).d q (q + 1)) =
    F.map ((identityDifferentialTestComplex q X).d q (q + 1)) ≫
      (θ.app (identityDifferentialTestComplex q X)).f (q + 1) at hcomm
  have hfirst : (θ.app (identityDifferentialTestComplex q X)).f q =
      (θ.app (identityDifferentialTestComplex q X)).f (q + 1) := by
    simpa only [identityDifferentialTestComplex_d, if_pos rfl, Functor.map_id,
      Category.comp_id, Category.id_comp] using hcomm
  let b := identityDifferentialTestAdjacentMap q X
  have hnat := congrArg
    (fun a : (F.mapHomologicalComplex (.up ℤ)).obj (identityDifferentialTestComplex (q + 1) X) ⟶
        (G.mapHomologicalComplex (.up ℤ)).obj (identityDifferentialTestComplex q X) => a.f (q + 1))
    (θ.naturality b)
  change F.map (b.f (q + 1)) ≫ (θ.app (identityDifferentialTestComplex q X)).f (q + 1) =
    (θ.app (identityDifferentialTestComplex (q + 1) X)).f (q + 1) ≫ G.map (b.f (q + 1)) at hnat
  have hb : b.f (q + 1) = 𝟙 X := identityDifferentialTestAdjacentMap_f_next q X
  have hsecond : (θ.app (identityDifferentialTestComplex q X)).f (q + 1) =
      (θ.app (identityDifferentialTestComplex (q + 1) X)).f (q + 1) := by
    simpa only [hb, Functor.map_id, Category.id_comp, Category.comp_id] using hnat
  exact hfirst.trans hsecond

private theorem cochainCoefficient_test_constant
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ))
    (X : C) (q : ℤ) :
    (θ.app (identityDifferentialTestComplex q X)).f q =
      (θ.app (identityDifferentialTestComplex 0 X)).f 0 := by
  let a (i : ℤ) : F.obj X ⟶ G.obj X := (θ.app (identityDifferentialTestComplex i X)).f i
  have hadj (i : ℤ) : a i = a (i + 1) := cochainCoefficient_test_neighbor θ X i
  change a q = a 0
  refine Int.induction_on (motive := fun i => a i = a 0) q rfl ?_ ?_
  · intro i ih
    exact (hadj (i : ℤ)).symm.trans ih
  · intro i ih
    calc
      a (-(i : ℤ) - 1) = a ((-(i : ℤ) - 1) + 1) := hadj (-(i : ℤ) - 1)
      _ = a (-(i : ℤ)) := congrArg a (sub_add_cancel _ _)
      _ = a 0 := ih

/-- Let independently universe-indexed `C,D` have zero morphisms, `F,G` preserve zero,
and `θ : H_F ⟶ H_G` be an actual natural transformation of their cochain readers.
For every unbounded complex `K` and integer `q`, the constructed underlying coefficient
has the original component
\((\theta_K)^q=\tau_{K^q}:F(K^q)\to G(K^q)\).
The test map `D_q(K^q) ⟶ K` is identity in degree `q`; adjacent test maps identify its
coefficient with that at `D₀(K^q)`.

Source: derived here from the actual test maps and integer induction. -/
theorem cochainCoefficient_component
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ))
    (K : CochainComplex C ℤ) (q : ℤ) :
    (θ.app K).f q = (cochainCoefficient θ).app (K.X q) := by
  let e := identityDifferentialTestToComplex K q
  have hnat := congrArg
    (fun a : (F.mapHomologicalComplex (.up ℤ)).obj (identityDifferentialTestComplex q (K.X q)) ⟶
        (G.mapHomologicalComplex (.up ℤ)).obj K => a.f q) (θ.naturality e)
  change F.map (e.f q) ≫ (θ.app K).f q =
    (θ.app (identityDifferentialTestComplex q (K.X q))).f q ≫ G.map (e.f q) at hnat
  have he : e.f q = 𝟙 (K.X q) := identityDifferentialTestToComplex_f_self K q
  have hfirst : (θ.app K).f q =
      (θ.app (identityDifferentialTestComplex q (K.X q))).f q := by
    simpa only [he, Functor.map_id, Category.id_comp, Category.comp_id] using hnat
  exact hfirst.trans (cochainCoefficient_test_constant θ (K.X q) q)

/-- For independently universe-indexed categories `C,D` with zero morphisms, functors
`F,G` preserving zero, and an actual `θ : H_F ⟶ H_G`, the native cochain extension of
the constructed underlying coefficient recovers the entire original transformation:
\(H(\tau)=\theta:H_F\to H_G\). Equality is established in every actual degree.

Source: derived here from the reconstructed component equation and native cochain maps. -/
theorem cochainCoefficient_mapHomologicalComplex
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ)) :
    (cochainCoefficient θ).mapHomologicalComplex (.up ℤ) = θ := by
  ext K q
  exact (cochainCoefficient_component θ K q).symm

/-- For independently universe-indexed categories `C,D` with zero morphisms and
functors `F,G` preserving zero, the actual coefficient map is bijective:
\(\mathrm{Nat}(F,G)\cong\mathrm{Nat}(H_F,H_G)\).
The forward map is the existing native cochain extension. The inverse is constructed
at the unbounded identity-differential test `D₀(X)`, and both inverse equations are
proved. No original-functor fullness or coefficient-reconstruction premise is supplied.

Source: constructed here from the actual reconstruction and native component formula. -/
def mapCochainComplexEquiv :
    (F ⟶ G) ≃ (F.mapHomologicalComplex (.up ℤ) ⟶ G.mapHomologicalComplex (.up ℤ)) where
  toFun α := α.mapHomologicalComplex (.up ℤ)
  invFun θ := cochainCoefficient θ
  left_inv α := by ext X; rfl
  right_inv θ := cochainCoefficient_mapHomologicalComplex θ

end CategoryTheory.NatTrans

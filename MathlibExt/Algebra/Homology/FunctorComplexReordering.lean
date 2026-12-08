/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import Mathlib.Algebra.Homology.Functor

/-!
# The actual inverse of native complex/functor reordering

Native Mathlib already views a complex of functors as a functor to
complexes. The inverse here uses the original degree evaluation functors
and original natural differential components. Original maps are reordered
componentwise. Identity component isomorphisms earn the equivalence with
the existing native forward functor.

This supplies arbitrary towers of complexes with their literal complex
of systems. No model, augmentation or desired equivalence is an input,
and the native forward functor is reused.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HomologicalComplex.FunctorComplexReordering

universe uT vT uV vV uI

variable {T : Type uT} [Category.{vT} T] {V : Type uV} [Category.{vV} V]
  [HasZeroMorphisms V] {ι : Type uI} (c : ComplexShape ι)

def inverse : (T ⥤ HomologicalComplex V c) ⥤ HomologicalComplex (T ⥤ V) c where
  obj F :=
    { X i := F ⋙ eval V c i
      d i j :=
        { app t := (F.obj t).d i j
          naturality t t' f := (F.map f).comm i j }
      shape i j h := by ext t; exact (F.obj t).shape i j h
      d_comp_d' i j k _ _ := by ext t; exact (F.obj t).d_comp_d i j k }
  map a :=
    { f i := Functor.whiskerRight a (eval V c i)
      comm' i j _ := by ext t; exact (a.app t).comm i j }
  map_id F := by ext i t; rfl
  map_comp a b := by ext i t; rfl

def unitIso : 𝟭 (HomologicalComplex (T ⥤ V) c) ≅
    HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙ inverse c :=
  NatIso.ofComponents (fun I => Hom.isoOfComponents
    (fun i => NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by simp))
    (fun i j _ => by ext t; simp)) (fun f => by ext i t; simp)

def counitIso : inverse c ⋙ HomologicalComplex.complexOfFunctorsToFunctorToComplex ≅
    𝟭 (T ⥤ HomologicalComplex V c) :=
  NatIso.ofComponents
    (fun F => NatIso.ofComponents
      (fun t => Hom.isoOfComponents (fun _ => Iso.refl _) (fun _ _ _ => by simp))
      (fun f => by ext i; simp))
    (fun a => by ext t i; simp)

/-- Both directions use original data and earned identity-component
isomorphisms. Native `asFunctor` remains the forward functor. -/
def equivalence : HomologicalComplex (T ⥤ V) c ≌ (T ⥤ HomologicalComplex V c) :=
  Equivalence.mk HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (inverse c) (unitIso c) (counitIso c)

end HomologicalComplex.FunctorComplexReordering

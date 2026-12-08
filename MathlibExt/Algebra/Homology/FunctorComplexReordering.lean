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
# Complexes of functors and functors to complexes

For a category T, a category V with zero morphisms, and a complex shape c,
complexes in the functor category T ⥤ V are equivalent to functors from T
to complexes in V. The forward functor evaluates a complex of functors at
each object of T; the inverse collects the degreewise evaluation functors
and the natural transformations given by the differentials.

Morphisms are reordered componentwise. The unit and counit of this
equivalence have identity components.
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

/-- The equivalence between complexes of functors and functors to complexes,
with identity components in its unit and counit. -/
def equivalence : HomologicalComplex (T ⥤ V) c ≌ (T ⥤ HomologicalComplex V c) :=
  Equivalence.mk HomologicalComplex.complexOfFunctorsToFunctorToComplex
    (inverse c) (unitIso c) (counitIso c)

end HomologicalComplex.FunctorComplexReordering

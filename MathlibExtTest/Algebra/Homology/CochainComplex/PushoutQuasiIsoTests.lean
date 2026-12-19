/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.CochainComplex.PushoutQuasiIso

/-!
# Direct clients of original cochain pushout quasi-isomorphism gluing

The original signed span map, original apex-leg map, original universal
properties, and actual original apex component remain explicit.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits

namespace PushoutQuasiIsoClients

variable {V : Type u} [Category.{v} V] [Abelian V]
variable {A B Z P A' B' Z' P' : CochainComplex V ℤ}
variable {i : A ⟶ B} {f : A ⟶ Z} {inB : B ⟶ P} {inZ : Z ⟶ P}
variable {i' : A' ⟶ B'} {f' : A' ⟶ Z'} {inB' : B' ⟶ P'} {inZ' : Z' ⟶ P'}
variable (hP : IsPushout i f inB inZ) (hP' : IsPushout i' f' inB' inZ')

example : (CochainComplex.pushoutShortComplex hP).f = biprod.lift i (-f) := rfl

example : (CochainComplex.pushoutShortComplex hP).g = biprod.desc inB inZ := rfl

example : (CochainComplex.pushoutShortComplex hP).X₃ = P := rfl

example [Mono i] : (CochainComplex.pushoutShortComplex hP).ShortExact :=
  CochainComplex.pushoutShortComplex_shortExact hP

variable (x : A ⟶ A') (y : B ⟶ B') (z : Z ⟶ Z') (p : P ⟶ P')
variable (wi : i ≫ y = x ≫ i') (wf : f ≫ z = x ≫ f')
variable (wB : inB ≫ p = y ≫ inB') (wZ : inZ ≫ p = z ≫ inZ')

example : (CochainComplex.pushoutShortComplexMap hP hP' x y z p wi wf wB wZ).τ₃ = p := rfl

example [Mono i] [Mono i'] (hx : QuasiIso x) (hy : QuasiIso y) (hz : QuasiIso z) : QuasiIso p :=
  CochainComplex.quasiIso_of_pushout hP hP' x y z p wi wf wB wZ hx hy hz

end PushoutQuasiIsoClients

end

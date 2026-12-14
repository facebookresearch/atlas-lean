/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.AlgebraEqualizer

open FirstOrder FirstOrder.Language

private inductive PointSymbol : ℕ → Type where
  | point : PointSymbol 0

private def marked : Language := ⟨PointSymbol, fun _ => Empty⟩

local instance : marked.Structure Bool where
  funMap s _ := by cases s; exact false
  RelMap r _ := Empty.elim r

private def collapse : Bool →[marked] Bool where
  toFun _ := false
  map_fun' s _ := by cases s; rfl
  map_rel' r _ := Empty.elim r

-- The equalizer contains the named point, but need not be the whole carrier.
example : Nonempty ↥((Hom.id marked Bool).eqLocus collapse) :=
  (Hom.id marked Bool).eqLocus_nonempty_of_constant collapse PointSymbol.point

example : true ∉ (Hom.id marked Bool).eqLocus collapse := by
  intro h
  exact Bool.noConfusion (Hom.mem_eqLocus.mp h)

-- The collapsing map factors uniquely through the equality substructure.
example : ∃! k : Bool →[marked] ↥((Hom.id marked Bool).eqLocus collapse),
    ((Hom.id marked Bool).eqLocus collapse).subtype.toHom.comp k = collapse :=
  ((Hom.id marked Bool).comp_eq_iff_existsUnique_eqLocusLift collapse collapse).mp
    (Hom.ext fun _ => rfl)

private def emptyLanguage : Language := ⟨fun _ => Empty, fun _ => Empty⟩

local instance : emptyLanguage.Structure Bool where
  funMap s _ := Empty.elim s
  RelMap r _ := Empty.elim r

private def boolNegationHom : Bool →[emptyLanguage] Bool where
  toFun := Bool.not
  map_fun' s _ := Empty.elim s
  map_rel' r _ := Empty.elim r

-- Without constants, two maps on a nonempty carrier can have empty equalizer.
example : IsEmpty ↥((Hom.id emptyLanguage Bool).eqLocus boolNegationHom) := by
  refine ⟨?_⟩
  rintro ⟨b, hb⟩
  have h : b = !b := Hom.mem_eqLocus.mp hb
  cases b <;> contradiction

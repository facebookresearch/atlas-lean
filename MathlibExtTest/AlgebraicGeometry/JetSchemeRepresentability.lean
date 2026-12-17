/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.JetSchemeRepresentability
import Mathlib.Tactic.Linter.Lint

/-! # Tests for finite-type jet schemes -/

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.JetArcFunctors
open WantedExt.AlgebraicGeometry.JetArcRepresentability

universe u

-- The natural bijection works on arbitrary tests, including nonaffine ones.
example (k : Type u) [Field k] (X : OverBase k) (h : IsFiniteTypeOverBase k X) (n : ℕ)
    (S T : OverBase k) (f : S ⟶ T) (g : T ⟶ (jetScheme k X h n).1.scheme) :
    (jetScheme k X h n).1.representation.hom.app (op S) (f ≫ g) =
      (thickening k n).map f ≫ (jetScheme k X h n).1.representation.hom.app (op T) g :=
  (jetScheme k X h n).1.representation.hom.naturality_apply f.op g

-- The jet scheme of Spec k is again terminal over Spec k in every order.
noncomputable example (k : Type u) [Field k] (n : ℕ) :
    let B : OverBase k := Over.mk (𝟙 (Spec (.of k)))
    let h : IsFiniteTypeOverBase k B := ⟨inferInstanceAs (LocallyOfFiniteType (𝟙 _)),
      inferInstanceAs (QuasiCompact (𝟙 _))⟩
    IsTerminal (jetScheme k B h n).1.scheme := by
  intro B h
  let M := (jetScheme k B h n).1
  have e (T : OverBase k) := (M.representation.app (op T)).toEquiv
  refine IsTerminal.ofUniqueHom (fun T ↦ (e T).symm (Over.mkIdTerminal.from _)) ?_
  intro T f
  apply (e T).injective
  exact Over.mkIdTerminal.hom_ext _ _

#print axioms WantedExt.AlgebraicGeometry.JetArcRepresentability.jetScheme
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.JetSchemeRepresentability

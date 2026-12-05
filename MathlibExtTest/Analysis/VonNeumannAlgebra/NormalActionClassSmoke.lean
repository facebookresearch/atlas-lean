/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.VonNeumannAlgebra.NormalAction
import Mathlib.Algebra.Group.PUnit
import Mathlib.GroupTheory.Perm.Basic

/-!
Consumer checks for normal-action coercions, homomorphism laws and inverse predual orbits.
The identity action is constructed on an arbitrary group with an arbitrary topology. Its
specializations include the one-element group and a genuinely nonabelian permutation group.
-/

namespace MathlibExtTest.NormalActionClassSmoke

open VonNeumannAlgebra

noncomputable section

set_option autoImplicit false

universe uG uH

variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {G : Type uG} [Group G] [TopologicalSpace G] {M : VonNeumannAlgebra H}

-- Passing the bundle to a function consumer uses its FunLike coercion.
example (α : NormalAction G M) (g : G) :
    (α : G → NormalStarAlgEquiv M M) g = α.toMonoidHom g := rfl

-- The generic homomorphism constructor uses MonoidHomClass, rather than the bundle's field.
example (α : NormalAction G M) (g : G) :
    (MonoidHom.ofClass α : G →* NormalStarAlgEquiv M M) g = α g := rfl

example (α : NormalAction G M) : α (1 : G) = (1 : NormalStarAlgEquiv M M) :=
  map_one α

example (α : NormalAction G M) (g h : G) : α (g * h) = α g * α h :=
  map_mul α g h

-- This checks the actual action law on algebra elements, including composition order.
example (α : NormalAction G M) (g h : G) (x : M) :
    α (g * h) x = α g (α h x) := by
  rw [map_mul α g h, NormalStarAlgEquiv.mul_apply]

-- Pointwise equality is enough for the bundle's FunLike extensionality principle.
example (α β : NormalAction G M) (h : ∀ g : G, α g = β g) : α = β :=
  DFunLike.ext α β h

-- The inverse in the actual predual action cancels the forward algebra action.
example (α : NormalAction G M) (g : G) (φ : normalFunctionalSpace M) (x : M) :
    (α.predualAction g φ : StrongDual ℂ M) (α g x) = (φ : StrongDual ℂ M) x := by
  rw [NormalAction.predualAction_apply, NormalStarAlgEquiv.symm_apply_apply]

private def identityAction (G : Type uG) [Group G] [TopologicalSpace G]
    (M : VonNeumannAlgebra H) : NormalAction G M where
  toMonoidHom := 1
  continuous_predual_orbit φ := by
    change Continuous fun _ : G => NormalStarAlgEquiv.predualActionHom M 1 φ
    exact continuous_const

private theorem identityAction_predual (g : G) (φ : normalFunctionalSpace M) :
    (identityAction G M).predualAction g φ = φ := by
  change NormalStarAlgEquiv.predualActionHom M 1 φ = φ
  rw [map_one]
  rfl

section TrivialGroup

variable [TopologicalSpace PUnit]

example (x : M) : identityAction PUnit M PUnit.unit x = x := rfl

example (φ : normalFunctionalSpace M) :
    (identityAction PUnit M).predualAction PUnit.unit φ = φ :=
  identityAction_predual PUnit.unit φ

end TrivialGroup

private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

-- These two group elements really fail to commute; no CommGroup assumption is available.
example : swap01 * swap12 ≠ swap12 * swap01 := by
  intro h
  have h0 := congrArg (fun σ : Equiv.Perm (Fin 3) => σ 0) h
  have h12 : (1 : Fin 3) = 2 := by
    simpa [swap01, swap12, Equiv.Perm.mul_apply, Equiv.swap_apply_def] using h0
  exact (by decide : (1 : Fin 3) ≠ 2) h12

section NonabelianGroup

variable [TopologicalSpace (Equiv.Perm (Fin 3))]

example (x : M) : identityAction (Equiv.Perm (Fin 3)) M (swap01 * swap12) x = x := rfl

example (φ : normalFunctionalSpace M) :
    (identityAction (Equiv.Perm (Fin 3)) M).predualAction (swap01 * swap12) φ = φ :=
  identityAction_predual (swap01 * swap12) φ

example (φ : normalFunctionalSpace M) :
    Continuous fun g : Equiv.Perm (Fin 3) =>
      (identityAction (Equiv.Perm (Fin 3)) M).predualAction g φ :=
  (identityAction (Equiv.Perm (Fin 3)) M).predualAction_continuous φ

end NonabelianGroup

end

end MathlibExtTest.NormalActionClassSmoke

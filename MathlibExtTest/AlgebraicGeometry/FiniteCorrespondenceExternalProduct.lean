/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.FiniteCorrespondenceExternalProduct
import Batteries.Tactic.Lint

/-! # Tests for component supports and multiplicities of the external product -/

open AlgebraicGeometry TopologicalSpace
open MathlibExt.AlgebraicGeometry.FiniteTransferCycleModels
open MathlibExt.AlgebraicGeometry.FiniteTransferProductModels

variable {k : Type} [Field k] (P : SmoothProductSystem k) (U X V Y : SmoothScheme k)
  (g : Generator U X) (h : Generator V Y)

-- Distinct components cannot be counted under the same generator: the projection is an embedding.
example : Function.Injective (finite_correspondence_external_product k P U X V Y g h).image := by
  let D := finite_correspondence_external_product k P U X V Y g h
  intro z w he
  change D.image z = D.image w at he
  have hs := congrArg (fun t : Generator (P.obj U V) (P.obj X Y) ↦
    (t.support : Set (productScheme (P.obj U V) (P.obj X Y)))) he
  rw [D.image_eq z, D.image_eq w] at hs
  have heq := D.projection.map.isClosedEmbedding.injective (inseparable_iff_closure_eq.mpr hs).eq
  exact Subtype.ext ((genericPoints.isGenericPoint_ofComponent z).symm.trans
    ((congrArg (fun x : externalScheme g h ↦ closure {x}) heq).trans
      (genericPoints.isGenericPoint_ofComponent w)))

-- Conversion of a generic length to a natural multiplicity never discards an infinite length.
include P in
example (z : irreducibleComponents (externalScheme g h)) :
    0 < (Module.length ((externalScheme g h).presheaf.stalk z.2.1.genericPoint)
      ((externalScheme g h).presheaf.stalk z.2.1.genericPoint)).toNat := by
  exact ENat.toNat_pos Module.length_pos.ne'
    ((finite_correspondence_external_product k P U X V Y g h).finiteLength z)

#print axioms finite_correspondence_external_product
#lint only unusedArguments in MathlibExt.AlgebraicGeometry.FiniteCorrespondenceExternalProduct

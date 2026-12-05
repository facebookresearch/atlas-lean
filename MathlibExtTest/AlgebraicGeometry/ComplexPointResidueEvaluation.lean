/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.ComplexPointResidueEvaluation

/-! The inverse is the structural scalar map, and evaluations commute with restricting the open. -/

open CategoryTheory AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry ComplexAnalytification ArithmeticModelHermitianMetrics
open WantedExt.AlgebraicGeometry.HermitianModels
open scoped AlgebraicGeometry

variable {Y : Over (Spec (.of ℂ))} (p : ComplexPoints Y.hom)

example (a : ℂ) : ((complexPointDictionary Y).residue p).symm a =
    BerkovichAnalytification.scalarMap ℂ Y p.schemePoint a := by
  apply ((complexPointDictionary Y).residue p).injective
  rw [RingEquiv.apply_symm_apply, (complexPointDictionary Y).scalars]

example (D : PointDictionary Y) : D.residue p = (complexPointDictionary Y).residue p := by
  ext t
  let c := (complexPointDictionary Y).residue p t
  have h : BerkovichAnalytification.scalarMap ℂ Y p.schemePoint c = t := by
    apply ((complexPointDictionary Y).residue p).injective
    exact (complexPointDictionary Y).scalars p c
  calc
    D.residue p t = D.residue p (BerkovichAnalytification.scalarMap ℂ Y p.schemePoint c) :=
      congrArg (D.residue p) h.symm
    _ = c := D.scalars p c

example {U V : Y.left.Opens} (e : V ≤ U) (hp : p.Mem V) (s : Γ(Y.left, U)) :
    (complexPointDictionary Y).residue p (Y.left.evaluation V p.schemePoint
      ((ComplexPoints.schemePoint_mem_iff p V).mpr hp) (Y.left.presheaf.map (homOfLE e).op s)) =
      ComplexPoints.eval s p (hp.mono e) := by
  rw [(complexPointDictionary Y).regular V _ p hp, ComplexPoints.eval_map]

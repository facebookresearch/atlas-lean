/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.AdelicCompletedMetric

/-! # Tests of the realized metric on the fixed-gauge completion -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open MathlibExt.AlgebraicGeometry
open PlacewiseMetrizedLineModels BoundaryMetricCompletionModels AdelicCompletionEvaluations
open WantedExt.AlgebraicGeometry.AdelicCompletionOperations
open scoped Topology

variable {K : Type} [Field K] (A : AdelicField K) (X : Over (Spec (.of K)))
  (L : X.left.Modules) (B : EffectiveBoundary A X) (v : A.places)
  (p : Point (A := A) (X := X) v) (z : Vector (L := L) v p)

-- Constant classes recover the input metric on every vector, including zero.
example (N : MetrizedLine A X L) :
    norm (completedMetric A X L B (constantClass B N)).metric v p z = norm N v p z :=
  ((completedMetric A X L B _).normalized v p z).trans (fibreNorm_constant B N v p z)

-- Every representative converges to the realized metric, not just the chosen representative.
example (f : CauchySequence (L := L) B) :
    Tendsto (fun n ↦ norm (f.val n) v p z) atTop
      (𝓝 (norm (completedMetric A X L B (Quotient.mk _ f)).metric v p z)) := by
  rw [(completedMetric A X L B _).normalized]
  exact fibreNorm_tendsto B f v p z

-- Continuity of the quotient norm holds even at zeros of the local section.
example (m : BoundaryMetricCompletion (L := L) B) (U : (placeScheme A X v).left.Opens)
    (s : Γ(placeLine A X L v, U)) :
    Continuous (fun q : {q : Point (A := A) (X := X) v // q.schemePoint ∈ U} ↦
      fibreNorm B m v q.val (ValuedLineFibres.evaluateSection _ _ _ s q.val q.2)) := by
  let r := completedMetric A X L B m
  exact ((r.metric.metric v).continuous U s).congr fun q ↦ r.normalized v q.val _

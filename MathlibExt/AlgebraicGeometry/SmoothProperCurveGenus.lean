/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/AlgebraicGeometry/JacobianChallenge.lean` (leanprover/lean-eval at
commit 38361be884302c7edce1908c4aef8296eb2cb27e, https://github.com/leanprover/lean-eval):
the signature of `genus`.
Copyright (c) 2026 Christian Merten. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Christian Merten
Modification notice: the implementation of this signature uses coherent cohomology.
-/

module

public import MathlibExt.AlgebraicGeometry.GeometricConstantSections
public import MathlibExt.AlgebraicGeometry.SmoothReduced

/-!
# Cohomological genus of a smooth proper curve

A proper smooth geometrically irreducible curve has only constant global functions. Its genus
is the dimension over its ground field of the first cohomology of its structure sheaf.
This is the genus convention in the Stacks Project, Definition 53.8.1 (Tag 0BY7).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries

universe u

namespace MathlibExt.AlgebraicGeometry.JacobianChallengeWanted.AlgebraicGeometry.JacobianChallenge

set_option linter.dupNamespace false in
/-- **Genus of a smooth proper curve.** For a curve over `k` that is proper, smooth of relative
dimension one and geometrically irreducible, its genus is the `k`-dimension of the first
cohomology of its structure sheaf. No choice of a `k`-rational point is needed.

Source: Christian Merten, algebraic Jacobian challenge (lean-eval, revision 38361be);
The Stacks Project, Definition 53.8.1, <https://stacks.math.columbia.edu/tag/0BY7>. -/
def genus {k : Type u} [Field k] (C : Over (Spec (.of k))) [IsProper C.hom]
    [SmoothOfRelativeDimension 1 C.hom] [GeometricallyIrreducible C.hom] : ℕ := by
  have : Smooth C.hom := SmoothOfRelativeDimension.smooth 1 C.hom
  have : GeometricallyReduced C.hom := by
    constructor
    apply (geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms
      (P := _root_.AlgebraicGeometry.IsReduced) (f := C.hom)).2
    intro L _ _
    apply isReduced_of_smooth_over_field (g :=
      Limits.pullback.snd C.hom (Spec.map (CommRingCat.ofHom (algebraMap k L))))
    infer_instance
  have : GeometricallyIntegral C.hom :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible C.hom
  have : IsIntegral C.left := GeometricallyIntegral.isIntegral_of_subsingleton C.hom
  have : HasConstantGlobalSections C.hom := HasConstantGlobalSections.of_geometricallyIntegral C.hom
  exact MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries.genus C.hom

end MathlibExt.AlgebraicGeometry.JacobianChallengeWanted.AlgebraicGeometry.JacobianChallenge

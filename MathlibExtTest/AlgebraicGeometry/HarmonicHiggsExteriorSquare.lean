/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.AlgebraicGeometry.HarmonicHiggsExteriorSquare
import MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModulesPluriharmonicHiggsIntegrable
import Mathlib.Tactic.Linter.Lint

/-! # Exterior-square normalization and integrability -/

#lint only unusedArguments in MathlibExt.AlgebraicGeometry.HarmonicHiggsExteriorSquare

open CategoryTheory Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.KahlerClassGeometry
open MathlibExt.AlgebraicGeometry.SmoothHarmonicBundleGeometry
open MathlibExt.AlgebraicGeometry.HarmonicHorizontalSheaves
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicSectionKernels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicModuleModels
open MathlibExt.AlgebraicGeometry.HolomorphicCotangentModuleModels
open MathlibExt.AlgebraicGeometry.HarmonicHolomorphicFrameModels
open scoped Manifold ContDiff Matrix

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Coordinates n) M] {r : ℕ}
  [IsManifold 𝓘(ℂ, Coordinates n) ∞ M]
  (B : SmoothComplexBundle n M r) (h : HermitianMetric B) (A : SmoothConnection B)
  [SectionCalculus B (unitaryPart B h A)] [BarMultiplicationCalculus B h A]
  [MathlibExt.AlgebraicGeometry.HolomorphicCoefficientSheaves.SheafCondition (Coordinates n) M]
  [KernelSheafCondition B h A]
  [CotangentSectionCalculus (n := n) (M := M)] [CotangentSheafCondition (n := n) (M := M)]
  [HasSheafify (Opens.grothendieckTopology M) AddCommGrpCat.{0}]
  [(Opens.grothendieckTopology M).WEqualsLocallyBijective AddCommGrpCat.{0}]
  (H : HarmonicHiggsModel B h A)

-- At the center of the frame the gauge is the identity: the commutator acts directly.
example (x : M) (s : holomorphicKernel B h A (H.frames x).domain) (u v : Coordinates n)
    (j : Fin r) :
    (((H.tensorFrames x 2).coordinates _ le_rfl
      (((harmonic_higgs_exterior_square B h A H).map.val.app (op (H.frames x).domain)).hom s)
      j).val ⟨x, (H.frames x).contains⟩) ![u, v] =
      let T := extractedTheta B h A (H.frames x).originalFrame x
      ((T u * T v - T v * T u) *ᵥ
        coordinateSection B (H.frames x).originalFrame (H.frames x).domain s.val x) j := by
  simpa only [(H.frames x).initial, inv_one, Matrix.one_mulVec] using
    (harmonic_higgs_exterior_square B h A H).formula x _ le_rfl s ⟨x, (H.frames x).contains⟩ u v j

-- Pluriharmonicity is needed for vanishing, not for the construction.
example (hh : IsPluriharmonic B h A) : (harmonic_higgs_exterior_square B h A H).map = 0 :=
  pluriharmonic_higgs_integrable B h A hh H (harmonic_higgs_exterior_square B h A H)

#print axioms harmonic_higgs_exterior_square

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.AlgebraicGeometry.MotivicFrameComplement

/-! The affine inclusion recovers the original frame on every test morphism into the complement. -/

open CategoryTheory AlgebraicGeometry
open MathlibExt.AlgebraicGeometry
open FiniteTransferCycleModels FiniteTransferProductModels MotivicStandardSchemes
open NisnevichTransferModels MotivicBundleModels GeneralMotivicBundleFrameMaps
open WantedExt.AlgebraicGeometry.GeneralMotivicBundleThom

variable {k : Type} [Field k] [HasSheafify (nisnevichTopology (k := k)) (ModuleCat.{1} ℤ)]
  (P : SmoothProductSystem k) (A : StandardSchemes P) (X : SmoothScheme k)
  (M : X.scheme.left.Modules) (d : ℕ) (G : BundleGeometry X M d)
  (φ : M ≅ SheafOfModules.free (R := X.scheme.left.ringCatSheaf) (Fin d))

example (T : SmoothScheme k) (t : T ⟶ G.complement) :
    (t ≫ (native_frame_complement k P A X M d G φ).map) ≫ A.complementInclusion d =
      (t ≫ G.complementInclusion) ≫ frameMap A G φ (nativeFrameOver A G φ) := by
  simp only [Category.assoc, (native_frame_complement k P A X M d G φ).square]

-- Any restriction of this frame is the constructed one, since the inclusion is monic.
example (r : G.complement ⟶ A.complement d)
    (hr : r ≫ A.complementInclusion d = G.complementInclusion ≫ frameMap A G φ
      (nativeFrameOver A G φ)) : r = (native_frame_complement k P A X M d G φ).map := by
  letI := A.open_immersion d
  apply Over.OverMorphism.ext
  apply (cancel_mono (A.complementInclusion d).left).mp
  exact congrArg (fun u : G.complement ⟶ A.affine d ↦ u.left)
    (hr.trans (native_frame_complement k P A X M d G φ).square)

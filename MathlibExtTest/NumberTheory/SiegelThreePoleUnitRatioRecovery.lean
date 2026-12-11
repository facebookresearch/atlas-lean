/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SiegelThreePoleUnitRatioRecovery

open MetaMathlibExt IsDedekindDomain NumberField

example (K : Type*) [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a b c X Y : K) :
    let U (t : K) := ∃ u : ((S : Set (HeightOneSpectrum (𝓞 K))).integer K)ˣ, (u.val : K) = t
    U (b-c) → U (b-a) → U (c-a) → U (X-a*Y) → U (X-b*Y) → U (X-c*Y) →
    ∀ P Q : K, P-c*Q ≠ 0 → (P-a*Q)/(P-c*Q) = (X-a*Y)/(X-c*Y) → X*Q = P*Y := by
  dsimp only
  intro u₁ u₂ u₃ u₄ u₅ u₆
  exact (siegel_three_pole_unit_ratio_recovery K S a b c X Y u₁ u₂ u₃ u₄ u₅ u₆).2.2.2.2

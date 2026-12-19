/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ThresholdAndPacket

/-! Tests for the insulin secretion measures of the threshold-and-packet model, as an importing
client: the first measure unfolds to the Dirac sum of the positive parts of the packets. -/

namespace DomainsTest.Biology.ThresholdAndPacket

open MeasureTheory WantedExt.Biology.ThresholdAndPacketWanted

/-- The first secretion measure is the sum, over units and firing times, of the Dirac mass at the
firing time weighted by the positive part of the packet held. -/
example (N : ℕ) (Gr R α ζ k ρ Γ γ Db : Fin N → ℝ) (h₁ : ∀ n, Gr n < R n) (h₂ : ∀ n, 0 < α n)
    (h₃ : ∀ n, 0 < ζ n) (h₄ : ∀ n, 0 < k n) (h₅ : ∀ n, 0 < ρ n) (h₆ : ∀ n, 0 < Γ n)
    (h₇ : ∀ n, 0 < γ n) (h₈ : ∀ n, 0 ≤ Db n) (τ : ℝ) (hτ : 0 ≤ τ) (G : ℝ → ℝ) (hGc hGp)
    (B J D : Fin N → ℝ → ℝ) (hd hDc hBb hJb hBo hJo hDo hBr hJr) :
    (threshold_and_packet_secretion N Gr R α ζ k ρ Γ γ Db h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ τ hτ G hGc hGp
      B J D hd hDc hBb hJb hBo hJo hDo hBr hJr).1.1 =
      Measure.sum fun n : Fin N => Measure.sum fun t : {t : ℝ // 0 ≤ t ∧ B n t ≤ G t} =>
        ENNReal.ofReal (J n t) • Measure.dirac (t : ℝ) :=
  rfl

end DomainsTest.Biology.ThresholdAndPacket

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PivotalVoter

open MathlibExt.GameTheory.SocialChoice ArrowWanted PivotalVoter

-- Under a dictatorship only the ballot selected by the rule can witness a social reversal.
example (v : Bool) (hv : IsPivotal (fun p : Profile (Fin 3) Bool => p false) v 1) : v = false := by
  obtain ⟨p, q, _, others, _, _, _, bottom, top⟩ := hv
  by_contra ne
  have h := bottom 0 (by decide)
  change (p false).lt 0 1 at h
  rw [others false (fun h => ne h.symm)] at h
  exact (q false).irrefl 1 ((q false).trans (top 0 (by decide)) h)

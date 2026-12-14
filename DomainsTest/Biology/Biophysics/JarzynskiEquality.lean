/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.JarzynskiEquality

/-!
# Tests of Hamiltonian energy balance

Under the standing hypotheses, the corollaries
`DomainsTest.Biology.Biophysics.JarzynskiEquality.positive_work_iff` and
`DomainsTest.Biology.Biophysics.JarzynskiEquality.negative_work_iff` characterize strictly
positive and strictly negative work by the corresponding strict endpoint energy inequalities.
Both concern nonzero energy changes.

## Main results

* `DomainsTest.Biology.Biophysics.JarzynskiEquality.positive_work_iff`: an energy increase is
  equivalent to positive work.
* `DomainsTest.Biology.Biophysics.JarzynskiEquality.negative_work_iff`: an energy decrease is
  equivalent to negative work.

Sources: C. Jarzynski, "Nonequilibrium equality for free energy differences", Phys. Rev. Lett.
78 (1997) 2690–2693, Eqs. (2a), (3) and the isolated-system argument (arXiv:cond-mat/9610209).
-/

namespace DomainsTest.Biology.Biophysics.JarzynskiEquality

open WantedExt.Biology.Biophysics.JarzynskiEqualityWanted

private theorem positive_work_iff {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (β ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (h : Hypotheses H β ts φ) (z₀ : PhaseSpace d) :
    0 < work H ts φ z₀ ↔ H 0 z₀ < H 1 (φ ts z₀) := by
  rw [work_eq H β ts φ h z₀]
  exact sub_pos

private theorem negative_work_iff {d : ℕ} (H : ℝ → PhaseSpace d → ℝ) (β ts : ℝ)
    (φ : ℝ → PhaseSpace d → PhaseSpace d) (h : Hypotheses H β ts φ) (z₀ : PhaseSpace d) :
    work H ts φ z₀ < 0 ↔ H 1 (φ ts z₀) < H 0 z₀ := by
  rw [work_eq H β ts φ h z₀]
  exact sub_neg

end DomainsTest.Biology.Biophysics.JarzynskiEquality

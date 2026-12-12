/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.QuantumMechanics.ModularBootstrap.AdmissibleSpinlessSpectrum

/-!
# Admissible spinless spectrum checks

Admissibility forces `c > 1` and positive weights, so no central charge `c ≤ 1` is admissible.
-/

public section

open WantedExt.Physics

namespace PhyslibExtTest.QuantumMechanics.ModularBootstrap.AdmissibleSpinlessSpectrum

-- An admissible spectrum has central charge above one.
example {c : ℝ} {t d : ℕ+ → ℝ} (h : admissibleSpinlessSpectrum.val c t d) : 1 < c :=
  ((admissibleSpinlessSpectrum.property c t d).mp h).1

-- An admissible spectrum has positive weights.
example {c : ℝ} {t d : ℕ+ → ℝ} (h : admissibleSpinlessSpectrum.val c t d) (n : ℕ+) :
    0 < d n :=
  ((admissibleSpinlessSpectrum.property c t d).mp h).2.2.1 n

-- Central charge at most one is never admissible.
example {c : ℝ} (hc : c ≤ 1) (t d : ℕ+ → ℝ) : ¬ admissibleSpinlessSpectrum.val c t d :=
  fun h => absurd ((admissibleSpinlessSpectrum.property c t d).mp h).1 (not_lt.mpr hc)

end PhyslibExtTest.QuantumMechanics.ModularBootstrap.AdmissibleSpinlessSpectrum

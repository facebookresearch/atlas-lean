/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # The one-loop QCD beta coefficient for three colors -/

namespace WantedExt.Physics

/-- For three colors and any number of quark flavors `n_f : ℕ`, including zero, the real one-loop
QCD beta coefficient is `b₀ = (33 - 2 * (n_f : ℝ)) / (12 * Real.pi)`. The flavor count is
converted to a real number before subtraction.

Source: Particle Data Group, [*Quantum Chromodynamics* (2024)][pdg], §9.1 and §9.1.1,
Eq. (9.3). For the alternative normalization, see A. Deur, S. J. Brodsky and G. F. de Téramond,
[*The QCD Running Coupling*][running], §3.2, Eqs. (3.6)–(3.7) and (3.13).

[pdg]: https://pdg.lbl.gov/2024/reviews/rpp2024-rev-qcd.pdf
[running]: https://slac.stanford.edu/pubs/slacpubs/16250/slac-pub-16448.pdf -/
public def_wanted one_loop_beta_coefficient_three_colors (n_f : ℕ) :
    { b₀ : ℝ // b₀ = (33 - 2 * (n_f : ℝ)) / (12 * Real.pi) }

end WantedExt.Physics

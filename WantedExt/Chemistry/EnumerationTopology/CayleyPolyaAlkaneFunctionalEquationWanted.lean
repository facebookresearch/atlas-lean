/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Chemistry.EnumerationTopology.AlkaneTrees
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Cayley–Pólya functional equation and dissymmetry theorem for alkanes -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

open Domains.Chemistry.EnumerationTopology

/-- Cayley–Pólya: with `A = ∑ aₙ xⁿ` and `T = ∑ tₙ xⁿ` in `ℚ⟦x⟧`,
`A = 1 + x Z(S₃; A)`, i.e. `6 (A - 1) = x (A³ + 3 A A(x²) + 2 A(x³))`; this equation determines
`A` uniquely; the dissymmetry theorem `T = x Z(S₄; A) - ½((A - 1)² - (A(x²) - 1))`, multiplied
by `24`; and the first values `aₙ = 1,1,1,2,4,8,17,39` and `tₙ = 1,1,1,2,3,5,9,18,35,75`.

Sources: G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische
Verbindungen*, Acta Math. 68 (1937), 145–254, https://doi.org/10.1007/bf02546665;
G. Pólya and R. C. Read, *Combinatorial Enumeration of Groups, Graphs, and Chemical Compounds*,
Springer, 1987, https://doi.org/10.1007/978-1-4612-4664-0. -/
public theorem_wanted cayley_polya_alkane_functional_equation :
    let a : ℕ → ℚ := fun n => (alkylRadicalCount n : ℚ)
    let A : PowerSeries ℚ := PowerSeries.mk a
    let A₂ : PowerSeries ℚ := PowerSeries.mk (expandSeq 2 a)
    let A₃ : PowerSeries ℚ := PowerSeries.mk (expandSeq 3 a)
    let A₄ : PowerSeries ℚ := PowerSeries.mk (expandSeq 4 a)
    let X : PowerSeries ℚ := PowerSeries.X
    6 * (A - 1) = X * (A ^ 3 + 3 * A * A₂ + 2 * A₃) ∧
    (∀ b : ℕ → ℚ,
      6 * (PowerSeries.mk b - 1) = X * (PowerSeries.mk b ^ 3 +
        3 * PowerSeries.mk b * PowerSeries.mk (expandSeq 2 b) +
        2 * PowerSeries.mk (expandSeq 3 b)) → b = a) ∧
    24 * PowerSeries.mk (fun n => (alkaneTreeCount n : ℚ)) =
      X * (A ^ 4 + 6 * A ^ 2 * A₂ + 3 * A₂ ^ 2 + 8 * A * A₃ + 6 * A₄) -
        12 * ((A - 1) ^ 2 - (A₂ - 1)) ∧
    (List.range 8).map alkylRadicalCount = [1, 1, 1, 2, 4, 8, 17, 39] ∧
    (List.range 10).map (fun n => alkaneTreeCount (n + 1)) = [1, 1, 1, 2, 3, 5, 9, 18, 35, 75]

end WantedExt.Chemistry.EnumerationTopology

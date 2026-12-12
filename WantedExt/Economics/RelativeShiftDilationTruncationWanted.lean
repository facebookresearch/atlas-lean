/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Economics.RelativeShiftDilationTruncationWanted

noncomputable def shiftDilateTruncate (F : ℝ → ℝ) (D A S : ℝ) : ℝ → ℝ :=
  fun φ => max 0 ((F ((φ - A) / D) - S) / (1 - S))

/-- **Relative shift, dilation and truncation of two productivity distributions.**
For a function `F₀ : ℝ → ℝ`, a dilation factor `D`, a shift `A` and a truncated
share `S`, the shift-dilation-truncation transform is
`shiftDilateTruncate F₀ D A S φ = max 0 ((F₀ ((φ - A) / D) - S) / (1 - S))`.
Let `Fi = shiftDilateTruncate F₀ Di Ai Si` and
`Fj = shiftDilateTruncate F₀ Dj Aj Sj` with `Di, Dj > 0` and `Si, Sj ∈ [0, 1)`,
and put `D = Di / Dj`, `A = Ai - D * Aj`, `S = (Si - Sj) / (1 - Sj)`. Then, as
functions on `ℝ`: if `Si > Sj` then `Fi = shiftDilateTruncate Fj D A S`, and if
`Si < Sj` then `Fj = shiftDilateTruncate Fi (1 / D) (-A / D) (-S / (1 - S))`.
So the relative transformation between two such distributions is again a shift, a
dilation and a left truncation, identified without knowing `F₀`.

The statement takes `F₀ : ℝ → ℝ` to be any function, with no monotonicity or limit
hypotheses. It generalises the source's Lemma 1, which states it for a cumulative
distribution function `F₀`; the source does not state it for other functions.

Source: P.-P. Combes, G. Duranton, L. Gobillon, D. Puga and S. Roux, "The productivity
advantages of large cities: distinguishing agglomeration from firm selection",
_Econometrica_ 80(6):2543–2594, 2012, https://doi.org/10.3982/ECTA8442: Section 2, the
distribution (13) of log productivity, and Section 3, Lemma 1 with equations (14)–(15)
(proof in the paper's Appendix C). (Read in the published version.) -/
theorem_wanted relativeShiftDilationTruncation
    (F₀ : ℝ → ℝ) (Di Ai Si Dj Aj Sj : ℝ)
    (hDi : 0 < Di) (hDj : 0 < Dj)
    (hSi0 : 0 ≤ Si) (hSi1 : Si < 1)
    (hSj0 : 0 ≤ Sj) (hSj1 : Sj < 1) :
    let Fi := shiftDilateTruncate F₀ Di Ai Si
    let Fj := shiftDilateTruncate F₀ Dj Aj Sj
    let D := Di / Dj
    let A := Ai - D * Aj
    let S := (Si - Sj) / (1 - Sj)
    (Si > Sj → Fi = shiftDilateTruncate Fj D A S) ∧
    (Si < Sj → Fj = shiftDilateTruncate Fi (1 / D) (-A / D) (-S / (1 - S)))

end WantedExt.Economics.RelativeShiftDilationTruncationWanted

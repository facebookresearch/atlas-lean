/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Trigonometric

/-! # Kosambi's map function -/

@[expose] public section

namespace WantedExt.Biology.KosambiMapFunctionWanted

/-- Kosambi's map function sends a nonnegative map distance `d`, measured in Morgans,
to the recombination fraction `(1 / 2) * Real.tanh (2 * d)`.

Sources: D. D. Kosambi, "The estimation of map distances from recombination values",
Annals of Eugenics 12 (1944), 172–175, pp. 172–173, equations (6)–(7),
https://doi.org/10.1111/j.1469-1809.1943.tb02321.x;
H. Zhao and T. P. Speed, "On genetic map functions", Genetics 142 (1996),
1369–1377, pp. 1369, 1371–1372, https://doi.org/10.1093/genetics/142.4.1369. -/
public def_wanted kosambiMapFunction :
    { rK : { d : ℝ // 0 ≤ d } → ℝ //
      ∀ d : { d : ℝ // 0 ≤ d }, rK d = (1 / 2) * Real.tanh (2 * d.val) }

end WantedExt.Biology.KosambiMapFunctionWanted

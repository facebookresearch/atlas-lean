/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionDefs

namespace WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted

open Matrix

/-- The response unfolds to `a + B X + E`. -/
example (a : Fin 2 → ℝ) (B : Matrix (Fin 2) (Fin 3) ℝ) (X : Unit → Fin 3 → ℝ)
    (E : Unit → Fin 2 → ℝ) :
    response a B X E () = a + B *ᵥ X () + E () := rfl

/-- With zero slope and zero residual, the response is the intercept. -/
example (a : Fin 2 → ℝ) (X : Unit → Fin 3 → ℝ) :
    response a (0 : Matrix (Fin 2) (Fin 3) ℝ) X (fun _ => 0) () = a := by
  simp [response]

/-- With zero slope, the response is intercept plus residual. -/
example (a : Fin 2 → ℝ) (X : Unit → Fin 3 → ℝ) (E : Unit → Fin 2 → ℝ) :
    response a (0 : Matrix (Fin 2) (Fin 3) ℝ) X E () = a + E () := by
  simp [response]

/-- With identity slope, zero intercept and zero residual, the response is `X`. -/
example (X : Unit → Fin 2 → ℝ) :
    response (0 : Fin 2 → ℝ) (1 : Matrix (Fin 2) (Fin 2) ℝ) X (fun _ => 0) () = X () := by
  simp [response]

/-- All-zero model gives the zero response. -/
example (X : Unit → Fin 2 → ℝ) :
    response (0 : Fin 1 → ℝ) (0 : Matrix (Fin 1) (Fin 2) ℝ) X (fun _ => 0) () = 0 := by
  simp [response]

end WantedExt.Biology.StatisticalGenetics.PearsonAitkenLawleySelectionWanted

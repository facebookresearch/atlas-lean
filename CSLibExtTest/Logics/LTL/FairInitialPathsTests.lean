/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.LTL.FairInitialPaths

namespace CSLibExtTest.Logics.LTL.FairInitialPathsTests

open Cslib.LTL WantedExt.Logic.FairInitialPathsWanted

variable {State Label Atom : Type} (lts : Cslib.LTS State Label) (initial : Set State)
  (labelling : State → Set Atom) (h : ∀ s, ¬ lts.IsTerminal s)

-- Every initial path is an infinite run.
example (run : ℕ → State)
    (hrun : run ∈ (fair_initial_path_semantics lts initial labelling h).initialPaths) :
    lts.OmegaRun run :=
  ((fair_initial_path_semantics lts initial labelling h).paths_spec run).mp
    (((fair_initial_path_semantics lts initial labelling h).initialPaths_spec run).mp hrun).1

-- The empty fairness assumption is truth.
example : (fair_initial_path_semantics lts initial labelling h).assumptionFormula [] =
    Formula.top :=
  (fair_initial_path_semantics lts initial labelling h).assumptionFormula_spec []

-- Fair satisfaction is inherited by every fair initial path.
example (A : List (FairnessConstraint Atom)) (φ : Formula Atom) (run : ℕ → State)
    (hsat : (fair_initial_path_semantics lts initial labelling h).satisfiesFair A φ)
    (hinit : run ∈ (fair_initial_path_semantics lts initial labelling h).initialPaths)
    (hfair : run ∈ (fair_initial_path_semantics lts initial labelling h).fairPaths A) :
    (fair_initial_path_semantics lts initial labelling h).holds run φ :=
  ((fair_initial_path_semantics lts initial labelling h).satisfiesFair_spec A φ).mp hsat
    run hinit hfair

end CSLibExtTest.Logics.LTL.FairInitialPathsTests

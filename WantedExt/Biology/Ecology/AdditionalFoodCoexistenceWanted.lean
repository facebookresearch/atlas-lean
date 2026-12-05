/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Global stability of coexistence in the additional-food predator–pest model

This module stated the global stability of the coexistence equilibrium of the additional-food
predator–pest model of `Domains.Biology.Ecology.AdditionalFoodPredatorPest` (Verma, Banerjee and
Parshad, Corollary 1, with `δ̂ > 0` and a positive equilibrium assumed) as a wanted theorem. It is
proved, under the same name, as `coexistence_globallyAsymptoticallyStable` in
`Domains.Biology.Ecology.AdditionalFoodCoexistence`, which also proves the positive equilibria, the
inequalities that the hypotheses force, the comparison with the classical condition
`γ < 1 + α ξ`, the local exponential stability of the equilibrium, and the reduction of the model to
the Rosenzweig–MacArthur model through which case (ii), as listed by Cheng, gives the global
attraction. Importing this module imports that one; the module states nothing itself.

Source: U. Verma, A. Banerjee and R. D. Parshad, "T(w)o Patch or Not T(w)o Patch: A Novel
Biocontrol Model", Mathematical Methods in the Applied Sciences 49 (2026), 14697–14743, numbering
of arXiv:2310.17003v2 (the version read): Theorem 3 and Corollary 1 (Section 2).
-/

module

public import Domains.Biology.Ecology.AdditionalFoodCoexistence

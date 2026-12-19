/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ZeroSuppressedThreeBitBand
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

-- Enumerate whole success sets for the two collision-endpoint triples.
-- Every retained count bin agrees, but the retained repeat-disjointness
-- audit separates the two physically different silent masses.
example :
    let w := fun (x : Fin 3 → ℚ) (S : Finset (Fin 3)) =>
      ∏ i : Fin 3,if i∈S then 1/(1+x i) else x i/(1+x i)
    let h := fun x n => (∑ S : Finset (Fin 3),if S.card=n then w x S else 0)/(1-w x ∅)
    let d := fun x => (∑ S : Finset (Fin 3),∑ T : Finset (Fin 3),
      if S.Nonempty ∧ T.Nonempty ∧ Disjoint S T then w x S*w x T else 0)/(1-w x ∅)^2
    let a : Fin 3 → ℚ := ![1,4,4]; let b : Fin 3 → ℚ := ![2,2,5]
    w a ∅<w b ∅ ∧ h a 1=h b 1 ∧ h a 2=h b 2 ∧ h a 3=h b 3 ∧ d a<d b := by decide +kernel

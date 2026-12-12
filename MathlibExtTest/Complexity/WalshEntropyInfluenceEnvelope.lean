/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.WalshEntropyInfluenceEnvelope
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Real

example {n : ℕ} (f : BoolCube n → ℝ) (hm : (𝔼 x,f x^2)=1)
    (hi : ∀ i,boolInfluence f i ∈ Set.Ioo (0:ℝ) 1) (S : Finset (Fin n))
    (ne : boolFourierCoeff n f S^2≠(∏ i∈S,boolInfluence f i)*∏ i∈univ \ S,(1-boolInfluence f i)) :
    -(∑ T,boolFourierCoeff n f T^2*log (boolFourierCoeff n f T^2)) <
      ∑ i,-(boolInfluence f i*log (boolInfluence f i)+
        (1-boolInfluence f i)*log (1-boolInfluence f i)) := by
  have h := walsh_entropy_influence_envelope f hm hi
  exact lt_of_le_of_ne h.2.1 (fun e => ne (congrFun (h.2.2.mp e) S))

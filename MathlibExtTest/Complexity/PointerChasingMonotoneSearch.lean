/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.PointerChasingMonotoneSearch

open MathlibExt.Computability.CommunicationComplexity

example {n : ℕ} (v : Fin n) (a b : Fin n → Fin n) :
    alternatingPointerPath a b v 2 true 1 = b (a v) := rfl

example : alternatingPathFormula 0 true (fun _ : Fin 0 → Fin 3 => true) = true := rfl

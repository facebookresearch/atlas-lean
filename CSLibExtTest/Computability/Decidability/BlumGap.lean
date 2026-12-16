/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.BlumGap

open Cslib.Decidability Cslib.BlumGapWanted

-- Doubling is computable, pointwise expansive, and not strictly expansive at zero.
example (Φ : BlumMeasure) : ∃ g : ℕ → ℕ, Computable g ∧
    BlumClass Φ g = BlumClass Φ (fun n => g n + g n) :=
  blum_gap Φ (fun x => x + x) (Primrec.nat_add.to_comp.comp Computable.id Computable.id)
    (fun _ => by omega)

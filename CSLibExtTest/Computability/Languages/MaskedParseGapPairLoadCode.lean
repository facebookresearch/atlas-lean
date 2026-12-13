/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.MaskedParseGapPairLoadCode
public meta import CSLibExt.Computability.Languages.MaskedParseGapPairLoadCode

import Mathlib.Tactic
open GapLoad
example : load (n:=3) (fun _ => 1) (fun p => p.1) 0 = 3 := by decide
example (h H : Fin 3 → Nat) (f g : Fin 3 × Fin 3 → Fin 3)
    (a : routes h f) (b : routes H g) (w : Fin 3 × Fin 3 → Nat)
    (pos : ∀ p : Fin 3 × Fin 3, p.1≤p.2 → 0<w p)
    (reads : ∀ i, i≠1 → load w f i=load w g i) (p : Fin 3 × Fin 3) (valid : p.1≤p.2) : f p=g p :=
  decode h H f g a b w pos {1} (by simpa using reads) (by intros; simp_all) p valid

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logic.AssociativeNormalModalLogicAk2IsLeast

/-!
# Normal extensions of the least associative modal logic

Characterize associative normal binary-diamond logics as normal logics containing `AK₂`,
using the leastness of `AK₂`.

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1 (a normal modal logic is associative if it
contains the associativity axiom, that is, if it contains `AK₂`), numbered as in
https://arxiv.org/abs/2506.16366v2.
-/

@[expose] public section

namespace AssociativeModalLogic.Wanted

/-- **Associative logics are the normal extensions of `AK₂`.** A normal binary-diamond logic
contains the associativity axiom exactly when it contains every formula valid on all associative
frames (`AK2`, with carriers in universe zero).

Source: S. B. Knudstorp, *Diamonds and dominoes: impossibility results for associative modal
logics*, The Journal of Symbolic Logic (2026), pp. 1–26,
https://doi.org/10.1017/jsl.2026.10256; Definition 2.1 (a normal modal logic is associative if it
contains the associativity axiom, that is, if it contains `AK₂`), numbered as in
https://arxiv.org/abs/2506.16366v2. -/
public theorem isAssociativeNormal_iff (L : Set (Formula ℕ)) :
    IsAssociativeNormal L ↔ IsNormal L ∧ {φ | AK2.{0, 0} φ} ⊆ L := by
  constructor
  · intro hL
    exact ⟨hL.1, ak2_isLeast.2 hL⟩
  · rintro ⟨hL, hAK2⟩
    exact ⟨hL, hAK2 ak2_isLeast.1.2⟩

end AssociativeModalLogic.Wanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Order.RelIso.Basic

/-!
# Finite successor-path frames

The class of Kripke models whose frame is a finite path under immediate successor, used by
Vidal to show that modal many-valued logics are undecidable.
-/

@[expose] public section

namespace Cslib.Modal

universe u v

/-- **Finite successor-path frames.** The class of Kripke models on `World` over `Atom` whose
accessibility relation is isomorphic to immediate successor on `Fin (k + 1)`, the frame
`({0, …, k}, {(i, i + 1) | 0 ≤ i < k})`, for some natural number `k`; valuations are
unrestricted, and `k = 0` gives the singleton frame.

Source: A. Vidal, “Undecidability and non-axiomatizability of modal many-valued logics”,
Journal of Symbolic Logic 87(4):1576–1605 (2022), published edition, §3, p. 1585 and Figure 1,
p. 1586, https://doi.org/10.1017/jsl.2022.32. -/
def successorPathFrames (World : Type u) (Atom : Type v) : Set (KripkeModel World Atom) :=
  {model | ∃ k : ℕ, Nonempty (RelIso model.rel (fun i j : Fin (k + 1) => i.val + 1 = j.val))}

end Cslib.Modal

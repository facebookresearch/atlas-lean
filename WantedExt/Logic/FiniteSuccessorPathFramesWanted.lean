/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Modal.Kripke
public import Mathlib.Order.RelIso.Basic

@[expose] public section

namespace MathlibExt.Logic.FiniteSuccessorPathFramesWanted

universe u v

/-- The class `𝓛` of frames isomorphic to
`({0, …, k}, {(i, i + 1) | 0 ≤ i < k})` for some natural number `k`.
Models on `World` over `Atom` represent their underlying frames; valuations are unrestricted.
Membership holds exactly when the accessibility relation is isomorphic to immediate successor
on `Fin (k + 1)`. Thus `k = 0` includes the singleton frame, and successor is computed in `ℕ`.

Source: A. Vidal, “Undecidability and non-axiomatizability of modal many-valued logics”,
Journal of Symbolic Logic 87(4):1576–1605 (2022), published edition, §3, p. 1585 and Figure 1,
p. 1586, https://doi.org/10.1017/jsl.2022.32. -/
def_wanted 𝓛 (World : Type u) (Atom : Type v) :
    {frames : Set (Cslib.Modal.KripkeModel World Atom) //
      ∀ model, model ∈ frames ↔
        ∃ k : ℕ, Nonempty
          (RelIso model.rel (fun i j : Fin (k + 1) => i.val + 1 = j.val))}

end MathlibExt.Logic.FiniteSuccessorPathFramesWanted

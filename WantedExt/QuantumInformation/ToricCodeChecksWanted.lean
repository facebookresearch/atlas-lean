/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.ToricCode

/-!
# Toric code check operators commute

For the `L × L` toric code with `2 ≤ L`, every vertex check commutes with every
face check, vertex checks commute among themselves, face checks commute among
themselves, and the products over all vertices and over all faces are the identity.
-/

namespace Cslib.CodingTheory

/-- **Toric code check operators commute.** For `2 ≤ L`, every vertex operator
`A_s` commutes with every face operator `B_p`, vertex operators commute among
themselves, face operators commute among themselves, and the products over all
`s` and over all `p` are `I`. Vertices and faces are indexed by
`ZMod L × ZMod L`; the products are over `Finset.univ.toList` order and are
well-defined since the factors commute.

Sources: A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*,
Annals of Physics 303 (2003), 2–30, Section 2 of the published article
(Section 1 of the arXiv version), paragraphs after equations (1) and (2);
E. Dennis, A. Kitaev, A. Landahl and J. Preskill, *Topological quantum memory*,
Journal of Mathematical Physics 43 (2002), 4452–4505, Section III.A. -/
theorem_wanted toricCode_checks_commute (L : ℕ) [NeZero L] (hL : 2 ≤ L) :
    (∀ x₁ y₁ x₂ y₂ : ZMod L,
      Commute (ToricCode.vertexCheck x₁ y₁).toMatrix
        (ToricCode.faceCheck x₂ y₂).toMatrix)
    ∧ (∀ x₁ y₁ x₂ y₂ : ZMod L,
      Commute (ToricCode.vertexCheck x₁ y₁).toMatrix
        (ToricCode.vertexCheck x₂ y₂).toMatrix)
    ∧ (∀ x₁ y₁ x₂ y₂ : ZMod L,
      Commute (ToricCode.faceCheck x₁ y₁).toMatrix
        (ToricCode.faceCheck x₂ y₂).toMatrix)
    ∧ ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
        (fun s => (ToricCode.vertexCheck s.1 s.2).toMatrix)).prod = 1
    ∧ ((Finset.univ : Finset (ZMod L × ZMod L)).toList.map
        (fun p => (ToricCode.faceCheck p.1 p.2).toMatrix)).prod = 1

end Cslib.CodingTheory

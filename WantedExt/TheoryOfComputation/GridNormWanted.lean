/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.GridRegularity

/-!
# Grid norms and grid regularity of Boolean matrices (Kelley–Lovett–Meka)

The Boolean density lower bound for the grid norm. The averaging formula and the
grid-regularity predicate are supplied by `CSLibExt.Complexity.GridRegularity`.
-/

@[expose] public section

namespace Cslib.GridNormWanted

open Cslib.Complexity.GridRegularity

/-- **A Boolean matrix's grid norm is at least its density.** For nonempty finite
index types `X` and `Y`, a Boolean matrix `B`, and integers `k, l ≥ 1`, let
`A x y = if B x y then 1 else 0`. The norm `gridNorm A k l` is
`(𝔼_{x₁,…,xₖ} 𝔼_{y₁,…,yₗ} ∏ᵢ ∏ⱼ A(xᵢ,yⱼ))^(1/(k*l))`, where all tuples,
including repeated indices, are averaged uniformly. It is at least
`δ = density B = 𝔼[A]`. The imported predicate `IsGridRegular A k l ε` means
`gridNorm A k l ≤ (1 + ε) * δ`.

Nonemptiness is explicit so the uniform averages have nonzero denominators.

Sources: Zander Kelley, Shachar Lovett and Raghu Meka, "Explicit separations between
randomized and deterministic Number-on-Forehead communication", ECCC TR23-124 (2023),
arXiv:2308.12451; Amir Abboud, Nick Fischer, Zander Kelley, Shachar Lovett and Raghu Meka,
"New Graph Decompositions and Combinatorial Boolean Matrix Multiplication Algorithms",
STOC (2024), arXiv:2311.09095; Zander Kelley and Raghu Meka, "Strong Bounds for
3-Progressions", FOCS (2023), arXiv:2302.05537. -/
theorem_wanted grid_norm_ge_density {X Y : Type*}
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (B : X → Y → Bool) (k l : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    density B ≤ gridNorm (fun x y => if B x y then 1 else 0) k l

end Cslib.GridNormWanted

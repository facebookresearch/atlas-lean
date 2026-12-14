/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Full rank in a tower of submodules -/

@[expose] public section

namespace WantedExt.LinearAlgebra.TowerFullRankWanted

/-- **Full rank in a tower of submodules.** Let $R$ be a principal ideal domain and
let $P \le N$ be submodules of an $R$-module $M$. If $M$ and $P$ are both isomorphic
to $R^n$ for the same $n$, then $N$ is isomorphic to $R^n$ as well.

Source: K. Conrad, *Modules over a PID*, Corollary 2.7. -/
public theorem_wanted tower_full_rank {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {M : Type*} [AddCommGroup M] [Module R M]
    (N P : Submodule R M) (n : ℕ) (hPN : P ≤ N)
    (hM : Nonempty (M ≃ₗ[R] (Fin n → R)))
    (hP : Nonempty (↥P ≃ₗ[R] (Fin n → R))) :
    Nonempty (↥N ≃ₗ[R] (Fin n → R))

end WantedExt.LinearAlgebra.TowerFullRankWanted

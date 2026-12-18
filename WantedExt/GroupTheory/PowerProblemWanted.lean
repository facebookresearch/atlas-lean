/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.GroupPowerProblem

@[expose] public section

namespace MathlibExt.GroupTheory.PowerProblemWanted

open Cslib.Decidability.GroupPowerProblem (PowerProblemSolvable)

/-- **Power problem of a finitely generated group.** For a surjective evaluation
`φ : FreeGroup (Fin m) →* G`, the inputs are signed words `x, y : Word m`, where
`Word m = List (Fin m × Bool)`. The predicate `powerProblem φ (x, y)` asks whether
`φ (FreeGroup.mk x)` belongs to `Subgroup.zpowers (φ (FreeGroup.mk y))`, equivalently
whether it equals `φ (FreeGroup.mk y) ^ k` for some `k : ℤ`.
`PowerProblemSolvable φ` means that a multi-stack Turing machine decides this predicate
on every input pair. Its truth is independent of the finite generating alphabet:
for two surjective evaluations `φ` and `ψ` of the same group, solvability is equivalent.

Source: J. McCool, "Unsolvable problems in groups with solvable word problem",
Canadian Journal of Mathematics 22 (1970), no. 4, 836–838, §1, p. 836,
https://doi.org/10.4153/CJM-1970-094-6. -/
public theorem_wanted powerProblemSolvable_iff
    (G : Type*) [Group G] (m n : ℕ)
    (φ : FreeGroup (Fin m) →* G) (ψ : FreeGroup (Fin n) →* G)
    (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ) :
    PowerProblemSolvable φ ↔ PowerProblemSolvable ψ

end MathlibExt.GroupTheory.PowerProblemWanted

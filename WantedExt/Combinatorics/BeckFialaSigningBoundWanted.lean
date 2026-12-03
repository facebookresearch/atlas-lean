/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Beck-Fiala signing bound for t-regular set systems
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Combinatorics.BeckFialaSigningBoundWanted

/-! Source record `AIM-COMBINATORICS-0037__20000912`. -/

open scoped BigOperators

/-- Random Beck–Fiala signing bound (AIM-COMBINATORICS-0037__20000912;
AIM Hereditary discrepancy, item 1.2): in the random set system on `Fin m`
elements and `Fin n` sets where each element lies in exactly `t` uniformly
random sets (membership `χ j i`, each element in exactly `t` sets), the
set system itself has a signing `ε` whose row discrepancies
`|∑ j, χ j i * ε j|` are all at most `C * √t`, with (counting) probability
tending to `1` as `m → ∞`. Only the set system is randomized; the signing
is existential. The constant `C` is uniform in `t`, `n`, and `m`. -/
def conjecture : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (t n : ℕ), t ≤ n → ∀ δ : ℝ, 0 < δ →
      ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
        ((Finset.univ.filter (fun χ : Fin m → Fin n → Bool =>
            (∀ j, (Finset.univ.filter (fun i => χ j i)).card = t) ∧
            ∃ ε : Fin m → Bool, ∀ i, |∑ j : Fin m,
              (if χ j i then (if ε j then (1 : ℝ) else -1) else 0)| ≤
              C * Real.sqrt (t : ℝ))).card : ℝ) /
          (Finset.univ.filter (fun χ : Fin m → Fin n → Bool =>
            ∀ j, (Finset.univ.filter (fun i => χ j i)).card = t)).card
          ≥ 1 - δ

/--
Claimed to hold (unrefereed): the Komlos conjecture, claimed to be proved in 2026 (Guo-Fang-Lu arXiv:2609.11189,
preprint; Karingula-Lovett arXiv:2609.20979, preprint), implies the deterministic Beck-Fiala bound K sqrt t for
every set system of maximum degree t, hence for every random t-regular system and for hereditary
discrepancy. This records external mathematics; no external Lean proof was replayed or imported
by this migration. Source: Guo, Fang, Lu, Vector balancing via directional total variation,
arXiv:2609.11189, Theorem 1.1, https://arxiv.org/abs/2609.11189; Karingula, Lovett, An
elementary proof of the Komlos conjecture, arXiv:2609.20979, https://arxiv.org/abs/2609.20979.
Moved from `OpenConjectures/Combinatorics/BeckFialaSigningBound`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.Combinatorics.BeckFialaSigningBoundWanted

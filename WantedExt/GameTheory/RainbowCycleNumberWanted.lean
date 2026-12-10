/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs

namespace MetaMathlibExt

@[expose] public section

namespace RainbowCycleNumber

/-- A positive-length directed cycle whose vertices have distinct part labels.
Addition in `Fin (m + 1)` includes the closing arc and allows cycles of length two. -/
def HasRainbowCycle {n k : ℕ} (G : Digraph (Fin n)) (part : Fin n → Fin k) : Prop :=
  ∃ (m : ℕ) (cycle : Fin (m + 1) → Fin n),
    Function.Injective (part ∘ cycle) ∧ ∀ i, G.Adj (cycle i) (cycle (i + 1))

/-- `AdmissiblePartCount d k` means that there is a digraph on finitely many vertices, with its
vertices split into `k` nonempty parts of at most `d` vertices each and arcs only between different
parts, in which every vertex has an incoming neighbor in each other part and no directed cycle of
positive length has its vertices in pairwise distinct parts (no rainbow cycle). -/
def AdmissiblePartCount (d k : ℕ) : Prop :=
  ∃ (n : ℕ) (G : Digraph (Fin n)) (part : Fin n → Fin k),
    Function.Surjective part ∧
    (∀ i, (Finset.univ.filter fun v => part v = i).card ≤ d) ∧
    (∀ u v, G.Adj u v → part u ≠ part v) ∧
    (∀ v j, j ≠ part v → ∃ u, part u = j ∧ G.Adj u v) ∧
    ¬ HasRainbowCycle G part

end RainbowCycleNumber

/-- The rainbow cycle number `R(d)`, for `d ≥ 1`, is the largest number of nonempty parts
in a finite partite directed graph with at most `d` vertices in each part, an incoming
neighbor of every vertex in each other part, and no rainbow directed cycle. The greatest-element
characterization includes both attainment and finiteness. Parts are nonempty, as for a partition.

Sources: B. R. Chaudhury, J. Garg, K. Mehlhorn, R. Mehta, and P. Misra,
*Improving EFX Guarantees through Rainbow Cycle Number*, EC 2021, arXiv:2103.01628;
H. Akrami, N. Alon, B. R. Chaudhury, J. Garg, K. Mehlhorn, and R. Mehta,
*EFX: A Simpler Approach and an (Almost) Optimal Guarantee via Rainbow Cycle Number*,
EC 2023, Operations Research (2024), arXiv:2205.07638. -/
public def_wanted rainbowCycleNumber (d : ℕ) (hd : 1 ≤ d) :
    {r : ℕ // IsGreatest {k | RainbowCycleNumber.AdmissiblePartCount d k} r}

end

end MetaMathlibExt

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Erdős Problem 635
-/
module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosProblem635Wanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-635`), CC BY 4.0 (Erdős Problem 635). -/

/-- Admissible tuple for Erdős Problem #635 [EP-635]: `t ≥ 1`,
`A ⊆ {1, …, N}`, with `b - a ∤ b` whenever `a, b ∈ A` and `b - a ≥ t`
(non-divisibility, as in the source). -/
structure Erdos635Data where
  /-- The threshold: `b - a ∤ b` is required only when `b - a ≥ t`. -/
  t : ℕ
  /-- The upper end of the range `{1, …, N}`. -/
  N : ℕ
  /-- The set `A ⊆ {1, …, N}`. -/
  A : Finset ℕ
  ht : 1 ≤ t
  hsub : A ⊆ Finset.Icc 1 N
  hndvd : ∀ a ∈ A, ∀ b ∈ A, t ≤ b - a → ¬ (b - a) ∣ b

/-- Density question of Erdős Problem #635 [EP-635], answered affirmatively per
erdosproblems.com/635: for each fixed `t ≥ 1`,
every admissible `A ⊆ {1, …, N}` satisfies `|A| ≤ (1 / 2 + ε) * N` for
`N` large, i.e. `|A| ≤ (1 / 2 + o_t(1)) * N`. -/
def conjecture : Prop :=
  ∀ t : ℕ, 1 ≤ t →
    ∀ ε : ℝ, 0 < ε →
      ∃ N₀ : ℕ, ∀ D : Erdos635Data, D.t = t → N₀ ≤ D.N →
        (D.A.card : ℝ) ≤ (1 / 2 + ε) * (D.N : ℝ)

-- Carried source audit `EP-635` (see the Moved/ record).

/--
Claimed to hold (unrefereed): The maintained page says the second question (|A| <= (1/2 + o_t(1)) N), which is
the only part formalized, 'has been resolved in the affirmative by ChatGPT-5.2 (prompted by
Leeham); Tao has since observed that a positive answer also follows fairly quickly from an
inequality due to Elliott [El79]'. The forum links a human-readable proof and a Lean
formalization. The database still lists #635 as open, because of the unformalized first
question. The Lean admissibility condition matches the source (natural subtraction harmless
since t >= 1). The evidence is a maintained-page remark plus an unrefereed proof; no published
paper. This records external mathematics; no external Lean proof was replayed or imported by
this migration. Source: T. F. Bloom, Erdos Problem #635 (accessed 26 Nov 2026),
https://www.erdosproblems.com/635; Erdos Problems forum thread 635,
https://www.erdosproblems.com/forum/thread/635. Moved from
`OpenConjectures/NumberTheory/ErdosProblem635`.
-/
public theorem_wanted conjecture_holds : conjecture

end MathlibExt.NumberTheory.ErdosProblem635Wanted

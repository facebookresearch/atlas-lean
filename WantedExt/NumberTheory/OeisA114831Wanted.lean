/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# OEIS A114831
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Rat.Floor
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA114831Wanted

/-! Source record `FC-OeisA114831`, ported from FormalConjectures
`OEIS/114831.lean` and checked against oeis.org/A114831. Each term
is the previous term plus the floor of the harmonic mean of the two
previous terms. Conjecture: the ratio of consecutive terms tends to
`sqrt(3)`. Test evaluations omitted (proofs live upstream). Status:
claimed to hold (unrefereed) (formal proof referenced upstream). -/

/-- The primary defining sequence `a`. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 =>
    let an1 : ℕ := a (n + 2)
    let an2 : ℕ := a (n + 1)
    let num : ℚ := (2 * an1 * an2 : ℕ).cast
    let den : ℚ := (an1 + an2 : ℕ).cast
    let harmonicTermFloor : ℕ := Int.toNat (num / den).floor
    an1 + harmonicTermFloor

/-- The ratio of consecutive terms tends to `sqrt(3)`. -/
def conjecture3 : Prop :=
  Filter.Tendsto (fun n : ℕ => ((a (n + 1) : ℝ)) / (a n : ℝ))
    Filter.atTop (nhds (Real.sqrt 3))

/--
Claimed to hold (unrefereed): The ratio limit is established by the pinned external contraction proof, replayed
against verbatim repository definitions in Lean 4.36 with two API-drift fixes and only the
standard axioms. The statement is separately compiled with repository Lean 4.35; no proof is
imported. Source: KitaKen1, OeisA114831FC.lean at 54cdeeed2ef5838e3aa61a3a228e6867802d20df,
https://github.com/KitaKen1/oeis-a114831-asymptotic/blob/54cdeeed2ef5838e3aa61a3a228e6867802d20df/lean/OeisA114831FC.lean.
Moved from `OpenConjectures/NumberTheory/OeisA114831`.
-/
public theorem_wanted conjecture3_holds : conjecture3

end MathlibExt.NumberTheory.OeisA114831Wanted

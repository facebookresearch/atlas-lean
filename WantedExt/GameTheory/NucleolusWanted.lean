/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.Nucleolus

@[expose] public section

namespace MathlibExt.GameTheory.NucleolusWanted

open ShapleyValue Nucleolus
open scoped BigOperators

/-- **Nucleolus and prenucleolus.** For a TU game on a finite, nonempty player set, the
prenucleolus consists of efficient payoff vectors minimizing the excess profile
lexicographically. The nucleolus minimizes the same profile among efficient, individually
rational vectors. Efficiency means that total payoff equals the grand coalition's worth;
individual rationality means that each payoff is at least the singleton coalition's worth.

The existing `excess v x S` is `v(S) - ∑ i ∈ S, x i`. The existing `excessProfile v x` lists
the excesses of every proper nonempty coalition in nonincreasing order, retaining equal
excesses with their multiplicities. The order on these lists is lexicographic. Finiteness
and nonemptiness are the standard player-set assumptions in the sources.

Sources: David Schmeidler, "The Nucleolus of a Characteristic Function Game", SIAM Journal
on Applied Mathematics 17 (1969), 1163–1170; Elon Kohlberg, "On the Nucleolus of a
Characteristic Function Game", SIAM Journal on Applied Mathematics 20 (1971), 62–66. -/
public theorem_wanted mem_prenucleolus_and_nucleolus_iff
    {Player : Type*} [Fintype Player] [DecidableEq Player] [Nonempty Player]
    (v : CoopGame Player) (x : Player → ℝ) :
    (x ∈ prenucleolus v ↔
      (∑ i, x i = v.charFun Set.univ) ∧
        ∀ y : Player → ℝ, (∑ i, y i = v.charFun Set.univ) →
          excessProfile v x ≤ excessProfile v y) ∧
    (x ∈ nucleolus v ↔
      ((∑ i, x i = v.charFun Set.univ) ∧ ∀ i, v.charFun {i} ≤ x i) ∧
        ∀ y : Player → ℝ,
          ((∑ i, y i = v.charFun Set.univ) ∧ ∀ i, v.charFun {i} ≤ y i) →
            excessProfile v x ≤ excessProfile v y)

end MathlibExt.GameTheory.NucleolusWanted

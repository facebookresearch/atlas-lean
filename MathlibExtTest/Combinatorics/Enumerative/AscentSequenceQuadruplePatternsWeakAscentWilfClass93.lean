/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscentSequenceQuadruplePatternsWeakAscentWilfClass93
import Mathlib.Data.List.Sublists
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for weak ascent Wilf equivalence and generating function, class 93

These tests check the two length-five avoidance families and derive their length-three count
from the positive-degree coefficients of the generating-function identity.

Source: David Callan and Toufik Mansour, *Ascent Sequences and Weak Ascent Sequences
Avoiding a Quadruple of Length-3 Patterns*, INTEGERS 25 (2025), Article A80,
Theorem 7 (`integers-2025-A80-thm-7`).
-/

/-
`mem_iff` is adapted from facebookresearch/atlas-lean,
revision aa27190d999f97b54625ee488c257c56ca277041,
MathlibExtTest/Combinatorics/Enumerative/WeakAscentWilfClass162.lean, declaration `mem_iff`.
Copyright (c) Meta Platforms, Inc. and affiliates. The source is licensed under its root LICENSE
and lists no individual authors.
-/

namespace MathlibExtTest.Combinatorics.Enumerative
namespace AscentSequenceQuadruplePatternsWeakAscentWilfClass93

open MetaMathlibExt

private abbrev leftPatterns : Finset (List ℕ) := {[0, 1, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1]}
private abbrev rightPatterns : Finset (List ℕ) := {[0, 1, 1], [1, 0, 2], [1, 2, 0], [2, 1, 0]}

private theorem mem_iff (w : List ℕ) (P : Finset (List ℕ)) (n : ℕ) :
    w ∈ weakAscentAvoiders P n ↔ w.length = n ∧ IsWeakAscentSeq w ∧
      ∀ p ∈ P, ∀ l ∈ w.sublistsLen p.length, ¬ ∀ i < p.length, ∀ j < p.length,
        (l.getD i 0 < l.getD j 0 ↔ p.getD i 0 < p.getD j 0) := by
  simp [weakAscentAvoiders, ContainsPattern, List.mem_sublistsLen, and_imp]

example : (weakAscentAvoiders leftPatterns 5).ncard =
    (weakAscentAvoiders rightPatterns 5).ncard := weakAscent_wilf_class93.1 5

example : [0, 0, 2, 1, 0] ∈ weakAscentAvoiders leftPatterns 5 ∧
    [0, 0, 2, 1, 0] ∉ weakAscentAvoiders rightPatterns 5 ∧
    [0, 0, 2, 0, 1] ∈ weakAscentAvoiders rightPatterns 5 ∧
    [0, 0, 2, 0, 1] ∉ weakAscentAvoiders leftPatterns 5 := by
  have ha : IsWeakAscentSeq [0, 0, 2, 1, 0] := by unfold IsWeakAscentSeq; decide
  have hb : IsWeakAscentSeq [0, 0, 2, 0, 1] := by unfold IsWeakAscentSeq; decide
  simp only [mem_iff, ha, hb, true_and]
  decide

example : (weakAscentAvoiders leftPatterns 3).ncard = 5 ∧
    (weakAscentAvoiders rightPatterns 3).ncard = 5 := by
  let F := PowerSeries.mk (fun n : ℕ => if n = 0 then (0 : ℤ) else
    ((weakAscentAvoiders leftPatterns n).ncard : ℤ))
  have h : F * ((1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2) =
      PowerSeries.X * (2 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1) :=
    weakAscent_wilf_class93.2
  have hleft : F * ((1 - 2 * PowerSeries.X) * (1 - PowerSeries.X) ^ 2) =
      F - PowerSeries.C (4 : ℤ) * (PowerSeries.X ^ 1 * F) +
        PowerSeries.C (5 : ℤ) * (PowerSeries.X ^ 2 * F) -
        PowerSeries.C (2 : ℤ) * (PowerSeries.X ^ 3 * F) := by
    simp only [map_ofNat]
    ring
  have hright : (PowerSeries.X : PowerSeries ℤ) *
      (2 * PowerSeries.X ^ 2 - 2 * PowerSeries.X + 1) =
      PowerSeries.X ^ 1 - PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 2 +
        PowerSeries.C (2 : ℤ) * PowerSeries.X ^ 3 := by
    simp only [map_ofNat]
    ring
  rw [hleft, hright] at h
  have h1 := congrArg (PowerSeries.coeff 1) h
  have h2 := congrArg (PowerSeries.coeff 2) h
  have h3 := congrArg (PowerSeries.coeff 3) h
  simp only [map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow, F, PowerSeries.coeff_mk] at h1 h2 h3
  norm_num only [ite_true, ite_false, mul_zero, mul_one, add_zero, sub_zero] at h1 h2 h3
  have hc : ((weakAscentAvoiders leftPatterns 3).ncard : ℤ) = 5 := by omega
  have hn : (weakAscentAvoiders leftPatterns 3).ncard = 5 := by exact_mod_cast hc
  exact ⟨hn, (weakAscent_wilf_class93.1 3).symm.trans hn⟩

end AscentSequenceQuadruplePatternsWeakAscentWilfClass93
end MathlibExtTest.Combinatorics.Enumerative

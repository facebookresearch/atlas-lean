/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.ArrayDNASynthesis
import Mathlib.Data.Fin.VecNotation

/-! Tests for the synthesis cost of DNA strands under the references `(ACGT)*` and `(TGCA)*`.

* the first bases of the two references, and `TGCA` as both the reverse and the complement of
  `ACGT`;
* costs computed from the definition, each as the length of a prefix that contains the strand as
  a subsequence while the prefix one base shorter does not:

| strand | under `(ACGT)*` | under `(TGCA)*` | sum | `4 * n + 1` |
|---|---|---|---|---|
| `ACGT` | `4` | `13` | `17` | `17` |
| `TGCA` | `13` | `4` | `17` | `17` |
| `ACAC` | `6` | `11` | `17` | `17` |
| `GATC` | `10` | `7` | `17` | `17` |
| `G` | `3` | `2` | `5` | `5` |
| `AA`, a homopolymer | `5` | `8` | `13` | `9` |

* the greedy formula against the definition, on `GA` under `(ACGT)*`;
* edge cases: the empty strand costs `0` under both references, so the sum identity needs
  `n ≥ 1`, and the homopolymer `AA` shows that it needs strands without homopolymers; a strand
  costs at least its length, so `TT`, which costs `8` under `(ACGT)*`, has no strand of two bases
  to pair with to `4 * 2 + 1`;
* the theorem at `ACGT` and `GATC`, and its complement form at `ACGT`, whose complement is
  `TGCA`. -/

open Domains.Biology.ComputationalBiology.ArrayDNASynthesis
open Domains.Biology.ComputationalBiology.ArrayDNASynthesis.Base

namespace DomainsTest.Biology.ComputationalBiology.ArrayDNASynthesis

/-! ### The references -/

example : acgt.take 8 = [A, C, G, T, A, C, G, T] := by decide
example : tgca.take 8 = [T, G, C, A, T, G, C, A] := by decide
example : [T, G, C, A] = [A, C, G, T].reverse := rfl
example : [A, C, G, T].map complement = [T, G, C, A] := rfl

/-! ### Costs from the definition -/

example : synthesisCost acgt [A, C, G, T] = 4 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost tgca [A, C, G, T] = 13 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost acgt [T, G, C, A] = 13 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost tgca [T, G, C, A] = 4 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost acgt [A, C, A, C] = 6 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost tgca [A, C, A, C] = 11 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost acgt [G, A, T, C] = 10 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost tgca [G, A, T, C] = 7 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost acgt [G] = 3 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost tgca [G] = 2 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)

/-! ### The greedy formula -/

-- `G` is the third base of `(ACGT)*`, and the next `A` is two bases later.
example : synthesisCost acgt [G, A] = 5 := by
  rw [← Stream'.drop_zero (s := acgt), synthesisCost_acgt_drop_cons, synthesisCost_acgt_drop_cons,
    synthesisCost_nil]
  decide

example : synthesisCost acgt [G, A] = 5 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)

/-! ### Edge cases -/

-- With no base, both costs are `0`, not `4 * 0 + 1`.
example : synthesisCost acgt [] + synthesisCost tgca [] = 0 := by
  simp [synthesisCost_nil]

-- The homopolymer `AA` costs `5` and `8`, which add to `13`, not `4 * 2 + 1`; its complement `TT`
-- costs `8` under `(ACGT)*`.
example : synthesisCost acgt [A, A] = 5 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost tgca [A, A] = 8 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example : synthesisCost acgt ([A, A].map complement) = 8 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)

-- A strand costs at least its length, so no strand of two bases costs `1`, the cost a partner of
-- `TT` would need under `(ACGT)*`.
example : synthesisCost acgt [T, T] = 8 :=
  synthesisCost_eq_of_sublist (by decide) (by decide)
example (S : List Base) (hS : S.length = 2) : 2 ≤ synthesisCost acgt S :=
  hS ▸ length_le_synthesisCost (exists_sublist_take_acgt S)

/-! ### The theorem -/

example :
    synthesisCost acgt (List.ofFn ![A, C, G, T]) + synthesisCost tgca (List.ofFn ![A, C, G, T]) =
      4 * 4 + 1 :=
  ((synthesisCost_acgt_add_synthesisCost_tgca (n := 4) (by decide)).1 ![A, C, G, T]
    (by decide)).1

example :
    min (synthesisCost acgt (List.ofFn ![G, A, T, C]))
      (synthesisCost tgca (List.ofFn ![G, A, T, C])) ≤ 2 * 4 :=
  ((synthesisCost_acgt_add_synthesisCost_tgca (n := 4) (by decide)).1 ![G, A, T, C]
    (by decide)).2

example :
    synthesisCost acgt (List.ofFn ![A, C, G, T]) +
      synthesisCost acgt (List.ofFn (complement ∘ ![A, C, G, T])) = 4 * 4 + 1 :=
  (synthesisCost_acgt_add_synthesisCost_tgca (n := 4) (by decide)).2.2 ![A, C, G, T] (by decide)

example : List.ofFn (complement ∘ ![A, C, G, T]) = [T, G, C, A] := by decide

end DomainsTest.Biology.ComputationalBiology.ArrayDNASynthesis

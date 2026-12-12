/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BoundedDisjointnessRank

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Protocol

example {n k d : ℕ} (p : Protocol {s : Finset (Fin n) // s.card ≤ k}
    {s : Finset (Fin n) // s.card ≤ k}) (depth : p.depth ≤ d)
    (h : p.Computes (fun x y => decide (Disjoint x.val y.val))) :
    Fintype.card {s : Finset (Fin n) // s.card ≤ k} ≤ 2 ^ d :=
  ((bounded_disjointness_rank n k).2 p h).trans (Nat.pow_le_pow_right (by decide) depth)

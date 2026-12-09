/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BMatching
public meta import Mathlib.Data.Fintype.Basic
public meta import MathlibExt.Combinatorics.BMatching

/-!
# Tests for b-matchings

* A loop at a vertex counts twice in its weighted degree.
* Parallel edges between the same two vertices add up their multiplicities.
* A capacity of $\top$ on every edge imposes no condition beyond the vertex bounds.
-/

@[expose] public section

namespace MathlibExtTest.Combinatorics.BMatching

open MathlibExt.Combinatorics.BMatching

-- A loop at `0` with multiplicity one counts twice.
#guard weightedDegree (fun _ : Fin 1 => (s(0, 0) : Sym2 (Fin 2))) (fun _ => 1) 0 = 2

-- Two parallel edges `0 — 1` with multiplicities one and two give degree three at `0`.
#guard weightedDegree (fun _ : Fin 2 => (s(0, 1) : Sym2 (Fin 2))) (fun e => e.val + 1) 0 = 3

/-- With capacity `⊤` on every edge, a capacitated b-matching is a b-matching. -/
example {V E : Type*} [DecidableEq V] [Fintype E] (ends : E → Sym2 V) (b : V → ℕ)
    (x : E → ℕ) : IsCapacitatedBMatching ends b (fun _ => ⊤) x ↔ IsBMatching ends b x := by
  simp [IsCapacitatedBMatching]

end MathlibExtTest.Combinatorics.BMatching

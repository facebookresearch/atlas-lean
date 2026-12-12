/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.ColorfulPathSampling
import Mathlib.Tactic

/-! # Directed witnesses, repeated walks and exact small coloring counts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §2.2.2, p. 18 and §3.5.5, p. 72. The following graph and coloring
examples test the local algorithm, not examples supplied by the source.
-/

open ColorfulPathSampling Finset

private def chain (u v : Fin 3) : Bool := decide (v.val = u.val + 1)

-- The only possible three-vertex directed path is 0→1→2. The DP returns it endpoint first.
-- Reusing the first color on vertex 2 loses the witness, although the underlying path exists.
example : search chain (id : Fin 3 → Fin 3) = some [2, 1, 0] ∧
    search chain (![0, 1, 0] : Fin 3 → Fin 3) = none := by decide +kernel

-- A two-cycle has arbitrarily long walks. It cannot supply three distinct vertices,
-- regardless of how either vertex is colored.
private def cycle (u v : Fin 2) : Bool := decide (u ≠ v)
example : walk cycle [0, 1, 0] ∧ ∀ c : Fin 2 → Fin 3, search cycle c = none := by
  constructor
  · unfold walk; decide +kernel
  · decide +kernel

-- All 27 independent color assignments to the chain: exactly the six permutations work.
example : #{c : Fin 3 → Fin 3 | (search chain c).isSome} = 6 := by decide +kernel

-- Two disjoint directed edges: 12 of the 16 binary colorings find some edge, strictly more
-- than the 8 which make the particular edge 0→1 colorful.
private def edges (u v : Fin 4) := decide ((u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 3))
example : #{c : Fin 4 → Fin 2 | (search edges c).isSome} = 12 ∧
    #{c : Fin 4 → Fin 2 | c 0 ≠ c 1} = 8 := by decide +kernel

-- Zero vertices always work, including on an empty graph.
example : search (fun _ _ : Fin 0 => false) (Fin.elim0 : Fin 0 → Fin 0) = some [] := rfl

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Immerman.Inst

/-! Tests for the inductive-counting development: the layers of a small graph, the count of an
iterated relation, values of fixed-width codes, and the closure of NL under complement. -/

namespace CSLibExtTest.Computability.Complexity.Immerman

open Cslib.Complexity.Immerman Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

/-- On the path $0 \to 1 \to 2 \to 3$, the layer of index $2$ holds the nodes within two steps. -/
example : reachLayer 4 (fun a b => b = a + 1) 0 2 = {0, 1, 2} := by decide

/-- The node $3$ is three steps away, so it is not in the layer of index $2$. -/
example : 3 ∉ reachLayer 4 (fun a b => b = a + 1) 0 2 := by decide

/-- Edges into nodes beyond the bound $N$ are not followed. -/
example : reachLayer 3 (fun a b => b = a + 1) 0 5 = {0, 1, 2} := by decide

/-- The last layer is the reachable set. -/
example : Relation.ReflTransGen (fun a b => b < 4 ∧ b = a + 1) 0 3 :=
  (mem_reachLayer_iff (G := fun a b => b = a + 1) (by norm_num)).1 (by decide)

/-- Counting the indices below $5$ in $\{1, 3\}$ gives $2$. -/
example : iterRel (fun m x y => y = x + if m ∈ ({1, 3} : Finset ℕ) then 1 else 0) 0 5 0 2 :=
  (iterRel_count _ 5 0 2).2 (by decide)

/-- The value of a fixed-width code. -/
example : codeValue (bin 3 5) = 5 := codeValue_bin (by norm_num)

/-- The closure of NL under complement. -/
example (L : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (h : L ∈ Cslib.Complexity.Classes.NL) : Lᶜ ∈ Cslib.Complexity.Classes.NL :=
  compl_mem_NL h

end CSLibExtTest.Computability.Complexity.Immerman

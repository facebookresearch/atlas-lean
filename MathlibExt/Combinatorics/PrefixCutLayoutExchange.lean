/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Adjacent exchanges in prefix cut layouts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines cut size and asks
for one largest cut. The order cost here sums all prefix cuts and admits signed weights; the local
exchange identity is not a maximum-cut approximation.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.PrefixCutLayoutExchange
open Finset
variable {V E : Type*} [DecidableEq V] [Fintype E]

/-- **Weight currently crossing a prefix boundary.** A list of endpoint pairs may
contain parallel edges and loops. An edge contributes its signed weight if exactly one
endpoint is already in the given prefix set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines a graph cut by the
edges crossing a subset. This finite signed table also permits repeated endpoint pairs; a loop
contributes nothing. -/
noncomputable def boundary (u v : E → V) (w : E → ℝ) (S : Finset V) :=
  ∑ e,if xor (decide (u e ∈ S)) (decide (v e ∈ S)) then w e else 0

/-- **Accumulated prefix-cut layout score.** Scan an order beginning at a specified
set of already visited vertices. On each insertion add the new boundary weight. For a
permutation starting from the empty set this is the sum of all prefix cut weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. The source asks for a largest cut.
The successive-boundary cost here is a different, order-sensitive objective. -/
noncomputable def cost (u v : E → V) (w : E → ℝ) (S : Finset V) : List V → ℝ
  | [] => 0
  | a::xs => boundary u v w (insert a S)+cost u v w (insert a S) xs

/-- **Endpoint incidence gain for introducing one vertex.** An incident nonloop
gains its weight if its other endpoint is outside the current prefix and loses that
weight otherwise. A loop is deliberately excluded even if it has the chosen endpoint twice.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31, and §3.4.2, pp. 60–61, which
computes, for unweighted graphs without loops, how the cut grows when one more vertex is placed:
its edges to the other side minus its edges to its own side. The signed weights, repeated
endpoint pairs and loops are this module's setting. -/
noncomputable def step (u v : E → V) (w : E → ℝ) (S : Finset V) (a : V) := ∑ e,
  if u e=v e then 0 else if u e=a then (if v e ∈ S then -w e else w e)
    else if v e=a then (if u e ∈ S then -w e else w e) else 0

/-- **Exact adjacent-exchange criterion for a weighted order.** In a finite edge
table with real weights, fix a prefix and a common suffix. Swapping two unseen
vertices changes the total exactly by the difference of their incident gains at the
prefix preceding both. The criterion is independent of the suffix and also of the order
used to reach the same prefix set. In particular moving the second vertex ahead strictly
lowers cost exactly when its own gain is smaller. Signed weights and loops are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.4, Definition 2.37 and Computational Problem 2.38, p. 31. Vadhan defines cut size; the
adjacent exchange and the cancellation of all unaffected prefixes are established here for an
ordered layout. -/
theorem exchange (u v : E → V) (w : E → ℝ) (S : Finset V) (pre post : List V) (a b : V) :
    let T := S ∪ pre.toFinset
    let L := cost u v w S (pre++a::b::post); let R := cost u v w S (pre++b::a::post)
    a ∉ T → b ∉ T → L-R=step u v w T a-step u v w T b ∧
      (R<L ↔ step u v w T b<step u v w T a) := by
  classical
  intro T L R ha hb
  have inc (W : Finset V) (c : V) (hc : c ∉ W) :
      boundary u v w (insert c W)-boundary u v w W=step u v w W c := by
    unfold boundary step; rw [← sum_sub_distrib]; apply sum_congr rfl; intro e _
    by_cases loop : u e=v e
    · simp [loop]
    · by_cases x : u e=c <;> by_cases y : v e=c <;>
        by_cases p : u e ∈ W <;> by_cases q : v e ∈ W <;>
        simp_all
  have split (W : Finset V) (P Q : List V) : cost u v w W (P++Q)=
      cost u v w W P+cost u v w (W ∪ P.toFinset) Q := by
    induction P generalizing W with
    | nil => simp [cost]
    | cons h t ih => simp only [List.cons_append,cost,ih,List.toFinset_cons]
                     rw [insert_union,union_insert]; ring
  have eq : L-R=step u v w T a-step u v w T b := by
    dsimp only [L,R]; rw [split,split]; simp only [cost]
    have x := inc T a ha; have y := inc T b hb
    dsimp only [T] at x y ⊢; rw [insert_comm b a]; linarith
  exact ⟨eq,by constructor <;> intro h <;> linarith⟩

end MathlibExt.Combinatorics.PrefixCutLayoutExchange

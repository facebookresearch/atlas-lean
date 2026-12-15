/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridXorStage
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridBlocks
public import CSLibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets.GridFinal

/-!
# Valiant's reduction: the zero-one grid matrix counts satisfying assignments

For a nonempty dense CNF formula `φ` whose clauses all have length `V`, the zero-one matrix of
the grid rule `valiantRule` has permanent congruent to `4 ^ numLits φ * satCount V φ` modulo
`2 ^ k`, for every ladder length `k` (Valiant, *The complexity of computing the permanent*, 1979).

The proof eliminates the ladders (`pm_gridMat_eq`), then the exclusive-or gadgets
(`pm_gridInt_eq`), splits the remaining matrix into clause, variable and two-vertex gadgets
(`pm_gridW`), and counts (`sum_choiceTerm`).
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

open Grid Cslib.Complexity.DenseSAT
open Cslib.Complexity.CountingCookLevin (satCount)

/-- **The permanent of the grid matrix modulo $2^k$.** Let $\varphi$ be a nonempty dense CNF
formula with $m$ clauses, all of length $V$, let $n$ be the number of slots of $\varphi$ that hold
a literal, and let $c$ be the number of assignments of $x_0, \dots, x_{V-1}$ that satisfy
$\varphi$. For every $k$, the permanent of the zero-one grid matrix (with parameters $m$, $V$ and
$k$) over $\mathbb{Z}/2^k\mathbb{Z}$ is the image of the natural number
$4^n \cdot c$. -/
theorem pm_gridMat_zmod (φ : CNF) (V : ℕ) (hφ : φ ≠ []) (hV : ∀ c ∈ φ, c.length = V) (k : ℕ) :
    pm (gridMat φ φ.length V k : Matrix _ _ (ZMod (2 ^ k))) =
      ((4 ^ numLits φ * satCount V φ : ℕ) : ZMod (2 ^ k)) := by
  have h2 : (2 : ZMod (2 ^ k)) ^ k = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ k)
  rw [pm_gridMat_eq, show ladderFamilyResult (gridMat φ φ.length V k) (gridLv φ) k gridLp gridLq
    (gridLadders φ φ.length V) = (gridInt φ φ.length V k : Matrix _ _ (ZMod (2 ^ k))) from rfl,
    pm_gridInt_eq φ V k h2,
    Finset.sum_congr rfl (fun T hT => pm_gridW φ V k hV hφ T (Finset.mem_powerset.1 hT)),
    ← Finset.mul_sum, ← Nat.cast_sum, sum_choiceTerm φ V hV, card_litCells φ V hV]
  push_cast
  rw [show (4 : ZMod (2 ^ k)) = 2 * 2 by norm_num, mul_pow]
  ring

/-- **The permanent of the gadget grid counts satisfying assignments.** Let $\varphi$ be a nonempty
dense CNF formula with $m$ clauses, all of length $V$, let $k$ be a natural number, and let
$N = (m + 1)(V + 1)(9 + 4k)$. Let $A$ be the $N \times N$ zero-one matrix of the grid rule of
Valiant's reduction for $\varphi$, $m$, $V$ and $k$: $A_{ij}$ is $1$ when the grid rule's entry
from $i$ to $j$ is true and $0$ otherwise. Then the permanent of $A$, the natural number
$\sum_\sigma \prod_{i < N} A_{i, \sigma(i)}$ over the permutations $\sigma$ of
$\{0, \dots, N - 1\}$, is congruent modulo $2^k$ to $4^n \cdot c$, where $n$ is the number of
slots of $\varphi$ that hold a literal and $c$ is the number of assignments of
$x_0, \dots, x_{V - 1}$ that satisfy every clause of $\varphi$.

The statement adapts Valiant's Lemma 3.1, which builds from a formula $F$ an integer matrix
$f(F)$ with $\operatorname{per} f(F) = 4^{t(F)} s(F)$, $s(F)$ the number of satisfying
assignments of $F$, from variable, clause and exclusive-or gadgets. Derived here: the grid layout
of the gadgets; a four-vertex exclusive-or gadget, which contributes a factor $2$ per literal
slot; an all-ones $2 \times 2$ block per literal slot, which contributes another factor $2$; and
the replacement of every weight $-1$ by a chain of $0$-$1$ gadgets of weight $2^k - 1$, which
makes the matrix a $0$-$1$ matrix and the identity one modulo $2^k$.

Source: L. G. Valiant, "The complexity of computing the permanent", Theoretical Computer Science
8 (1979), 189-201, Lemma 3.1. -/
theorem valiantRule_entrySum_mod (φ : CNF) (V : ℕ) (hφ : φ ≠ []) (hV : ∀ c ∈ φ, c.length = V)
    (k : ℕ) :
    (∑ σ : Equiv.Perm (Fin (valiantRule.size φ.length V k)),
      ∏ i : Fin (valiantRule.size φ.length V k),
        (if valiantRule.entry φ φ.length V k i (σ i) then 1 else 0)) % 2 ^ k =
      (4 ^ numLits φ * satCount V φ) % 2 ^ k :=
  entrySum_mod_eq φ φ.length V k _ (pm_gridMat_zmod φ V hφ hV k)

end MetaMathlibExt.Complexity.KeyTheorems.PermanentSharpPComplete.Gadgets

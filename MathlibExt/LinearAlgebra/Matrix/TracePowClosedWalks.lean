/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Closed walks and traces of matrix powers

Let `A` be a square matrix over a commutative semiring, with rows and columns indexed by a finite
type `α`, viewed as the weighted adjacency matrix of a digraph on `α`. For `n ≥ 1`, the trace of
`A ^ n` is the total weight of the closed walks of length `n`: the sum, over all sequences
`f : Fin n → α`, of `∏ j, A (f j) (f (j + 1))`, with the indices `j + 1` read modulo `n`. For the
zero-one matrix of a relation `r` on `α`, it is the number of such cyclic sequences whose
cyclically consecutive entries are related. This is the transfer-matrix method for closed walks.
Stanley takes the edge weights in a commutative ring; the results here hold over every commutative
semiring, which includes counting in `ℕ`.

## Main results

* `Matrix.pow_succ_apply_eq_sum_prod_cons_snoc`: `(A ^ (k + 1)) a b` is the sum over the
  intermediate vertices `f : Fin k → α` of the weights of the walks `a, f 0, …, f (k - 1), b`.
* `Matrix.trace_pow_eq_sum_prod_cyclic`: for `n ≥ 1`,
  `trace (A ^ n) = ∑ f : Fin n → α, ∏ j, A (f j) (f (j + 1))`.
* `Matrix.card_cyclic_rel_eq_trace_pow`: for a relation `r` and `n ≥ 1`, the number of
  `f : Fin n → α` with `r (f j) (f (j + 1))` for every `j` is the trace of the `n`-th power of
  the zero-one matrix of `r`.

## Implementation notes

The proofs follow private lemmas of the module
`MathlibExt.Combinatorics.SimpleGraph.TorusDominationTransfer`, which state the first two results
with the matrix indices transposed.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed., Cambridge University Press,
  2012, Section 4.7.1: Theorem 4.7.1 and the proof of Corollary 4.7.3.
-/

@[expose] public section

open Finset

namespace Matrix

variable {α R : Type*} [Fintype α] [DecidableEq α] [CommSemiring R]

/-- **Entries of the matrix power $A^{k+1}$ as sums over walks.** Let $A$ be a square matrix over
a commutative semiring, indexed by a finite type $\alpha$, let $k$ be a natural number and
$a, b \in \alpha$. Then $(A^{k+1})_{ab}$ is the sum, over all sequences
$f = (f_0, \dots, f_{k-1})$ of intermediate vertices, of the products
$\prod_{i=0}^{k} A_{c_i c_{i+1}}$ of the entries of $A$ along the walk
$c = (a, f_0, \dots, f_{k-1}, b)$:
$$(A^{k+1})_{ab} = \sum_{f} A_{a f_0} A_{f_0 f_1} \cdots A_{f_{k-1} b},$$
which is $A_{ab}$ for $k = 0$.

Stanley states this for every power $A^n$, with $A^0 = I$, of the adjacency matrix of a finite
digraph whose edge weights lie in a commutative ring: $(A^n)_{ij}$ is the total weight of the walks
of length $n$ from $v_i$ to $v_j$.

Source: R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed. (2012), Section 4.7.1,
proof of Theorem 4.7.1. -/
theorem pow_succ_apply_eq_sum_prod_cons_snoc (A : Matrix α α R) (k : ℕ) (a b : α) :
    (A ^ (k + 1)) a b =
      ∑ f : Fin k → α, ∏ i : Fin (k + 1),
        A (Fin.cons (α := fun _ => α) a f i) (Fin.snoc (α := fun _ => α) f b i) := by
  induction k generalizing a with
  | zero => simp [Finset.univ_unique, Fin.snoc_zero]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, ← (Fin.consEquiv (fun _ : Fin (k + 1) => α)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Fin.consEquiv_apply, ← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ (n := k + 1)]
    simp only [Fin.cons_zero, Fin.cons_succ]

/-- **Trace of a matrix power $A^n$, $n \ge 1$, as a sum over closed walks.** Let $A$ be a square
matrix over a commutative semiring, indexed by a finite type $\alpha$, and let $n \ge 1$. Then
$$\operatorname{tr}(A^n) = \sum_{f} \prod_{j=0}^{n-1} A_{f(j)\, f(j+1)},$$
where $f$ runs over all sequences $f : \{0, \dots, n-1\} \to \alpha$ and the index $j + 1$ is read
modulo $n$; each summand is the weight of the closed walk $f(0), f(1), \dots, f(n-1), f(0)$.

Stanley states this for the adjacency matrix $A$ of a finite digraph $D$ whose edge weights lie in
a commutative ring, as $C_D(n) = \operatorname{tr} A^n$ for the total weight $C_D(n)$ of the
closed walks of length $n$.

Source: R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed. (2012), Section 4.7.1,
Theorem 4.7.1 and the proof of Corollary 4.7.3 ($C_D(n) = \operatorname{tr} A^n$). -/
theorem trace_pow_eq_sum_prod_cyclic (A : Matrix α α R) (n : ℕ) [NeZero n] :
    (A ^ n).trace = ∑ f : Fin n → α, ∏ j : Fin n, A (f j) (f (j + 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne n)
  rw [trace, ← (Fin.consEquiv (fun _ : Fin (k + 1) => α)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [diag_apply, pow_succ_apply_eq_sum_prod_cons_snoc]
  refine Finset.sum_congr rfl fun f _ => ?_
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [Fin.consEquiv_apply, Fin.snoc_eq_cons_rotate, finRotate_apply]

/-- **Cyclic sequences of length $n \ge 1$ with related consecutive entries counted by a trace.**
Let $r$ be a relation on a finite type $\alpha$, let $M$ be its zero-one matrix, with natural
number entries $M_{ab} = 1$ if $r(a, b)$ and $0$ otherwise, and let $n \ge 1$. Then the number of
sequences $f : \{0, \dots, n-1\} \to \alpha$ with $r(f(j), f(j+1))$ for every $j$, the index
$j + 1$ read modulo $n$, is $\operatorname{tr}(M^n)$: the number of closed walks of length $n$ in
the digraph of $r$.

Stanley takes the edge weights in a commutative ring such as $\mathbb C$, where the weight $1$ on
every edge makes $C_D(n) = \operatorname{tr} A^n$ the number of closed walks of length $n$.

Source: R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed. (2012), Section 4.7.1,
Theorem 4.7.1 and the proof of Corollary 4.7.3, for the weight $1$ on every edge. -/
theorem card_cyclic_rel_eq_trace_pow (r : α → α → Prop) [DecidableRel r] (n : ℕ) [NeZero n] :
    #{f : Fin n → α | ∀ j : Fin n, r (f j) (f (j + 1))} =
      ((of fun a b => if r a b then 1 else 0 : Matrix α α ℕ) ^ n).trace := by
  rw [trace_pow_eq_sum_prod_cyclic, Finset.card_filter]
  refine Finset.sum_congr rfl fun f _ => ?_
  simp only [of_apply, Fintype.prod_boole]
  split_ifs <;> trivial

end Matrix

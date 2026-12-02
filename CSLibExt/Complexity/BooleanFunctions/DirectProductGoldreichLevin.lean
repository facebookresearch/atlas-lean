/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.GoldreichLevin
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Direct-product Goldreich–Levin amplification

The first `k * n` bits of a flat input describe `k` consecutive `n`-bit membership queries. The
last `k` bits give the coefficients of the parity of the replies. The query batch and the combining
map are fixed before any reply is seen. The definition extends the positive-`k` construction to
`k = 0` by returning the empty parity, `false`.

## References

* Marco L. Carmosino, Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova,
  *Learning Algorithms from Natural Proofs*, CCC 2016, LIPIcs 50, 10:1–10:24,
  [§4, pp. 10:13 and 10:15, with $p = 2$, and §5.3, step 1](https://doi.org/10.4230/LIPIcs.CCC.2016.10).
-/

public section

namespace Cslib.Complexity.BooleanFunctions

open MetaMathlibExt.Complexity.KeyTheorems.GoldreichLevin (xorDot)

/-- **Direct-product Goldreich–Levin amplification.** For an `n`-bit Boolean function `f` and
`k` blocks, bit `i * n + j` of the input is bit `j` of block `i`. Bit `k * n + i` is mask bit `i`.
The output is the inner product over $\mathrm{GF}(2)$ of the mask and the `k` evaluations of `f`
on the blocks. At `k = 0` it is `false`; at `n = 0` each query is the unique empty block.
This is Carmosino–Impagliazzo–Kabanets–Kolokolova, §4, pp. 10:13 and 10:15, specialized to $p = 2$.
-/
def directProductGL {n k : ℕ} (f : (Fin n → Bool) → Bool) (input : Fin (k * n + k) → Bool) :
    Bool :=
  xorDot (fun i => f (fun j => input ((finProdFinEquiv (i, j)).castAdd k)))
    (fun i => input (i.natAdd (k * n)))

/-- **Odd number of selected true replies.** The amplified output is true exactly when the count
of blocks with a true reply and a true mask bit is odd. -/
theorem directProductGL_eq_true_iff {n k : ℕ} (f : (Fin n → Bool) → Bool)
    (input : Fin (k * n + k) → Bool) :
    directProductGL f input = true ↔
      (Finset.univ.filter (fun i =>
        input (i.natAdd (k * n)) && f (fun j => input ((finProdFinEquiv (i, j)).castAdd k)))).card
        % 2 = 1 := by
  simp [directProductGL, xorDot, Bool.and_comm]

/-- **Nonadaptive evaluation in `k` membership queries.** For each flat input there is a batch of
`k` queries and a way to combine their replies that compute the amplified bit for every oracle
`f`. The batch is indexed by `Fin k`, so repeated blocks still count as separate queries. -/
theorem directProductGL_nonadaptive {n k : ℕ} (input : Fin (k * n + k) → Bool) :
    ∃ (query : Fin k → Fin n → Bool) (combine : (Fin k → Bool) → Bool),
      ∀ f : (Fin n → Bool) → Bool, directProductGL f input = combine (fun i => f (query i)) :=
  ⟨fun i j => input ((finProdFinEquiv (i, j)).castAdd k),
    fun replies => xorDot replies (fun i => input (i.natAdd (k * n))), fun _ => rfl⟩

end Cslib.Complexity.BooleanFunctions

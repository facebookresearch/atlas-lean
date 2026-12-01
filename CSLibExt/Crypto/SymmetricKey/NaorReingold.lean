/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.DiffieHellman
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Naor–Reingold pseudorandom function

`eval` is the group-valued Naor–Reingold keyed map. The construction uses a generator `g` of a
cyclic group of prime order `q`, but the evaluation formula makes sense for any group element
and any natural modulus `q`, using `Cslib.Crypto.PublicKey.gpow` for the final power. It starts
from the leading key entry and multiplies by one key entry per true bit, so it uses at most
`n` multiplications in `ZMod q` and one call to `gpow` for an `n`-bit input. A universal hash
can be applied separately to the group element to obtain bits. No security or running-time
theorem is stated.

## References

* Moni Naor and Omer Reingold, *Number-Theoretic Constructions of Efficient Pseudo-Random
  Functions*, Journal of the ACM 51(2):231–262 (2004), https://doi.org/10.1145/972639.972643.
* Dan Boneh and Victor Shoup, *A Graduate Course in Applied Cryptography*, version 0.6 (2023),
  Exercise 10.4 (evaluation formula), p. 424, https://toc.cryptobook.us/book.pdf.
-/

@[expose] public section

namespace Cslib.Crypto.NaorReingold

open scoped BigOperators

variable {q n : ℕ} {G : Type*} [Group G]

/-- **Naor–Reingold pseudorandom function.** Let $G$ be a group, $g \in G$, and $q,n$ natural
numbers. For key $a=(a_0,\ldots,a_n)\in (\mathbb Z/q\mathbb Z)^{n+1}$ and input bits
$x=(x_1,\ldots,x_n)$, return $g^{v(e)}$, where $e=a_0\prod_{i:x_i=1}a_i$ is computed in
$\mathbb Z/q\mathbb Z$ and $v(e)$ is its least nonnegative representative if $q>0$, or $|e|$
if $q=0$ (so the exponent ring is $\mathbb Z$). In Lean, bit `x i` selects key entry `a i.succ`.
No true bits, including the empty input, leave the exponent equal to $a_0$ in the exponent ring.
This is the evaluation formula in Boneh and Shoup, version 0.6, Exercise 10.4 (p. 424); their
setting takes $q$ prime and $g$ a generator of $G$ of order $q$. -/
def eval (g : G) (a : Fin (n + 1) → ZMod q) (x : Fin n → Bool) : G :=
  PublicKey.gpow g (Fin.foldl n (fun e i => if x i then e * a i.succ else e) (a 0))

/-- **Selected-product formula for Naor–Reingold evaluation.** In any group $G$, for natural
numbers $q,n$, base $g \in G$, key $a\in (\mathbb Z/q\mathbb Z)^{n+1}$ and $n$ input bits $x$,
the evaluation fold returns $g^{v(e)}$ for the finite product $e=a_0\prod_{i:x_i=1} a_i$ in
$\mathbb Z/q\mathbb Z$. The empty product is $1$, and $v(e)$ is the least nonnegative
representative when $q>0$ and the absolute value when $q=0$. -/
theorem eval_eq_pow (g : G) (a : Fin (n + 1) → ZMod q) (x : Fin n → Bool) :
    eval g a x = g ^ (a 0 * ∏ i ∈ Finset.univ.filter (fun i => x i = true), a i.succ).val := by
  have fold_eq (m : ℕ) (b : Fin m → Bool) (f : Fin m → ZMod q) (e : ZMod q) :
      Fin.foldl m (fun t i => if b i then t * f i else t) e =
        e * ∏ i, if b i then f i else 1 := by
    induction m generalizing e with
    | zero => simp
    | succ m ih =>
      rw [Fin.foldl_succ, Fin.prod_univ_succ, ih]
      cases b 0 <;> simp [mul_assoc]
  rw [eval, PublicKey.gpow, Finset.prod_filter, fold_eq]

end Cslib.Crypto.NaorReingold

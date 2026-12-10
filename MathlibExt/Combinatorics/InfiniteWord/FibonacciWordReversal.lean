/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciWord
import MathlibExt.Combinatorics.InfiniteWord.KimberlingFibonacciWord
import MathlibExt.Combinatorics.Words.FibonacciFactorization

/-!
# Reversal of factors of Erickson's Fibonacci strings

Erickson puts the older word on the left in the concatenation recurrence. Reversing the
standard `fibWord` switches the order; complementing its letters matches Erickson's seeds.
The proof in `KimberlingFibonacciWord` writes the standard $f_{n+2}$ as the concatenation
of $f_0^R,\ldots,f_n^R$ followed by two letters. Thus $f_n^R$ occurs in $f_{n+2}$.
Reversing this occurrence and complementing the letters gives the bound in Erickson's convention.
-/

namespace MetaMathlibExt

/-- **Finite Fibonacci strings in older-word-first order.** With zero-based indexing,
the value at $n$ is $F_{n+1}$, so the values at $0$ and $1$ are the one-letter words $0$ and $1$.
In general, the value at $n+1$ is the reversal of the standard finite Fibonacci word $f_n$
with $0$ and $1$ interchanged. Here `false` represents $0$ and `true` represents $1$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 1, “Strings”,
Exercise 26, p. 15 (PDF p. 20),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The reversed, complemented description implements the source's concatenation recurrence. -/
@[expose] public def ericksonFibWord : ℕ → List Bool
  | 0 => [false]
  | n + 1 => ((fibWord n).map Bool.not).reverse

/-- **Older-word-first concatenation.** For every positive index $k$, the word $F_{k+2}$
is $F_k$ followed by $F_{k+1}$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 1, “Strings”,
Exercise 26, p. 15 (PDF p. 20),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
public theorem ericksonFibWord_add_two (n : ℕ) :
    ericksonFibWord (n + 2) = ericksonFibWord n ++ ericksonFibWord (n + 1) := by
  cases n with
  | zero => rfl
  | succ n => simp only [ericksonFibWord, fibWord_add_two n, List.map_append, List.reverse_append]

/-- **The reversal of a Fibonacci string occurs two stages later.** For every positive $k$,
the reversal of the older-word-first string $F_k$ is a contiguous substring of $F_{k+2}$.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 1, “Strings”,
Exercise 26(h), p. 16 (PDF p. 21), with the definition on p. 15 (PDF p. 20),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks for some later stage; the witness $k+2$ is a strengthening. -/
public theorem ericksonFibWord_reverse_isInfix_add_two (n : ℕ) :
    (ericksonFibWord n).reverse <:+: ericksonFibWord (n + 2) := by
  cases n with
  | zero => exact ⟨[], [true], rfl⟩
  | succ n =>
    simpa only [ericksonFibWord, List.map_reverse, List.reverse_reverse] using
      ((fibWord_reverse_isInfix_add_two n).map Bool.not).reverse

/-- **The factor language of the older-word-first Fibonacci strings is closed under reversal.**
A finite binary word occurs as a contiguous substring of some $F_k$ if and only if its
reversal occurs as a contiguous substring of some $F_m$. This includes the empty word.

Source: Jeff Erickson, *Models of Computation*, Spring 2018, Lecture 1,
“Strings”, Exercise 26(h), p. 16 (PDF p. 21),
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise asks about whole Fibonacci strings; closure for all factors is proved here. -/
public theorem ericksonFibWord_factor_reverse_iff (w : List Bool) :
    (∃ n, w.reverse <:+: ericksonFibWord n) ↔ ∃ n, w <:+: ericksonFibWord n := by
  have lift {v : List Bool} : (∃ n, v <:+: ericksonFibWord n) →
      ∃ m, v.reverse <:+: ericksonFibWord m := by
    rintro ⟨n, h⟩
    exact ⟨n + 2, h.reverse.trans (ericksonFibWord_reverse_isInfix_add_two n)⟩
  exact ⟨fun h => by simpa only [List.reverse_reverse] using lift h, lift⟩

end MetaMathlibExt

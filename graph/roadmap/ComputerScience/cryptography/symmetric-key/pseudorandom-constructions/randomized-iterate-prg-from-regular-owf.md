# Randomized iterate: pseudorandom generators from regular one-way functions

Haitner, Harnik and Reingold introduced the randomized iterate, interleaving a regular one-way function with independent pairwise-independent hashes, and obtained pseudorandom generators with seed length $O(n \log n)$ from regular one-way functions.

**Theorem (Haitner–Harnik–Reingold, 2011).** Let $f : \{0,1\}^n \to \{0,1\}^n$ be a regular one-way function and let $h_1, h_2, \dots$ be independently chosen functions from a family of pairwise-independent hash functions $\{0,1\}^n \to \{0,1\}^n$. Define the randomized iterate $x_0 = x$ and $x_i = h_i(f(x_{i-1}))$. For every $i$ polynomial in $n$, given $(f(x_i), h_1, \dots, h_i)$ it is infeasible to compute $x_i$; consequently a hard-core bit of each $x_i$ (such as the Goldreich–Levin bit) is pseudorandom given the subsequent iterates. Using a bounded-space generator to derandomize the choice of $h_1, \dots, h_m$, one obtains a pseudorandom generator from any regular one-way function with seed length $O(n \log n)$; for one-way functions of known regularity the construction applies directly, and the technique also improves constructions from arbitrary one-way functions.

## Expansion

The core lemma is that the randomized iterate is hard to invert at every step: an inverter for $x_i$ from $(f(x_i), \bar h)$ yields an inverter for $f$, because by regularity $f(x_{i-1})$ and then $x_i$ are distributed close to uniform over the image regardless of earlier steps, and the hashes make the iterates behave like fresh samples. Outputting a hard-core bit at each step gives a sequence of unpredictable bits, hence pseudorandom by Yao's next-bit theorem. Replacing truly independent hash functions by the output of Nisan's generator for space-bounded computation shrinks the seed while preserving hardness.

Key unstated prerequisites needed before this node is ready for formalization:

- Regular one-way functions and pairwise-independent hash families.
- Goldreich–Levin hard-core predicates and Yao's next-bit unpredictability criterion.
- Nisan's pseudorandom generator for space-bounded computation.

## Depends on

- [One-way function families](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-function.md)

## Proof depends on

- [Pseudorandom generators exist if and only if one-way functions exist](../pseudorandom-generators/pseudorandom-generators-exist-if-and-only-if.md)
- [One-way function families](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-function.md)

## Sources

- I. Haitner, D. Harnik and O. Reingold, "On the Power of the Randomized Iterate", SIAM J. Comput. 40(6) (2011), 1486–1528, [https://doi.org/10.1137/080721820](https://doi.org/10.1137/080721820) (main theorems on the randomized iterate).

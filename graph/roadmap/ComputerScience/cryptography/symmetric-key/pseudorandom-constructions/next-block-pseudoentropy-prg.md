# Next-block pseudoentropy and efficient pseudorandom generators from one-way functions

Haitner, Reingold and Vadhan showed that every one-way function yields next-block pseudoentropy, and turned this into a pseudorandom generator with seed length $\tilde O(n^4)$ using only non-adaptive calls to the one-way function.

**Theorem (Haitner–Reingold–Vadhan, 2013).** Let $f : \{0,1\}^n \to \{0,1\}^n$ be a one-way function and let $X$ be uniform on $\{0,1\}^n$. Then the random variable $Z = (f(X), X_1, \dots, X_n)$, viewed as a sequence of $n + 1$ blocks, has next-block pseudoentropy at least $H(Z) + \omega(\log n)$: there are random variables $Y_1, \dots, Y_{n+1}$ with $(Z_1, \dots, Z_{i-1}, Y_i)$ computationally indistinguishable from $(Z_1, \dots, Z_i)$ for each $i$ and $\sum_i H(Y_i \mid Z_1, \dots, Z_{i-1}) \ge H(Z) + \omega(\log n)$. By repetition, entropy equalization and randomness extraction, this gap yields a pseudorandom generator with seed length $\tilde O(n^4)$ whose evaluation makes only non-adaptive calls to $f$.

## Expansion

The proof shows that predicting the bits of $X$ one at a time, given $f(X)$ and the earlier bits, is computationally harder than it is information-theoretically, by relating a next-bit predictor to an inverter for $f$. The resulting pseudoentropy gap is converted to a pseudorandom generator by taking many independent copies, randomly shifting blocks to equalize entropy across positions, and applying universal hashing to each position to extract nearly uniform bits whose count exceeds the seed length.

Key unstated prerequisites needed before this node is ready for formalization:

- Next-block pseudoentropy and its relation to computational indistinguishability.
- Entropy equalization and the leftover hash lemma for extraction.
- Hard-core predicates and inversion reductions for one-way functions.

## Depends on

- [One-way function families](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-function.md)

## Proof depends on

- [Pseudorandom generators exist if and only if one-way functions exist](../pseudorandom-generators/pseudorandom-generators-exist-if-and-only-if.md)
- [One-way function families](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/is-one-way-function.md)

## Sources

- I. Haitner, O. Reingold and S. Vadhan, "Efficiency Improvements in Constructing Pseudorandom Generators from One-Way Functions", SIAM J. Comput. 42(3) (2013), 1405–1430, [https://doi.org/10.1137/100814421](https://doi.org/10.1137/100814421) (main theorem on next-block pseudoentropy from one-way functions).

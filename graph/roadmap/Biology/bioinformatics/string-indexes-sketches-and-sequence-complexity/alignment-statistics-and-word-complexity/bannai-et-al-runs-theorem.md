# The runs theorem (Bannai-I-Inenaga-Nakashima-Takeda-Tsuruta)

Every string of length n contains fewer than n runs, maximal repetitions of exponent at least two, and the sum of their exponents is less than 3n; the proof assigns to each run a distinct position through Lyndon roots.

Let $w$ be a string of length $n\ge1$ over a totally ordered alphabet. A run is a maximal periodic factor $w[i..j]$ with smallest period $p$ such that $j-i+1\ge2p$, maximal in the sense that it cannot be extended to the left or right with the same period; its exponent is $(j-i+1)/p$. Let $\rho(w)$ be the number of runs.

**Theorem (Bannai–I–Inenaga–Nakashima–Takeda–Tsuruta, 2017).** Under the hypotheses above,

$$
\rho(w)<n\qquad\text{and}\qquad\sum_{\text{runs }r}\exp(r)<3n,
$$

This proves the conjecture of Kolpakov and Kucherov. Each run contains a Lyndon root with respect to one of two opposite orders on the alphabet whose starting position is assigned injectively to the run. The same idea gives a linear-time algorithm for computing all runs over alphabets whose letters can be sorted in linear time; this algorithmic statement is separate from the combinatorial bound.

## Depends on

None.

## Proof depends on

- [Lyndon words are primitive](../../../../Combinatorics/combinatorics-on-words/finite-words/lyndon-and-primitive-words/is-primitive-word-of-is-lyndon-word.md)
- [Periodicity lemma of Fine and Wilf](../../../../TheoryOfComputation/decision-procedures/word-equation-algorithms/systems-of-equations/fine-and-wilf-periodicity-lemma.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Runs, periods and Lyndon roots with respect to two lexicographic orders.
2. Injective assignment of a distinct position (Lyndon root start) to each run.
3. Bound |runs| < n, sum of exponents < 3n, and linear-time computation.

## Sources

- [H. Bannai, T. I, S. Inenaga, Y. Nakashima, M. Takeda and K. Tsuruta, *The “Runs” Theorem*, SIAM Journal on Computing (2017)](https://doi.org/10.1137/15m1011032)

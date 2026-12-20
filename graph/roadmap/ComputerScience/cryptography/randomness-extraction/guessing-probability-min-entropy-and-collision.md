# Guessing probability, min-entropy and collision probability

Let $X$ have probability mass function $p$ on a nonempty finite set $S$. Its guessing probability,
the success probability of the best fixed guess, is $\gamma(X)=\max_{x\in S}p(x)$. Its
**min-entropy**, in bits, is

$$
H_\infty(X)=-\log_2\gamma(X).
$$

## Remarks

- [Point-mass threshold for min-entropy](le-min-entropy-iff.md)
- [Collision probability](collision-probability.md)
- [Collision probability as a sum of squares](collision-probability-eq-sum-sq.md)
- [Collision probability is at most the largest point mass](../../../InformationTheory/information-inequalities/hypothesis-testing-hashing-and-typicality/leftover-hash-lemma-collision-probability-of-the/collision-le-of-le.md)

## Sources

- D. Boneh and V. Shoup, [*A Graduate Course in Applied Cryptography*, version 0.4](https://crypto.stanford.edu/~dabo/cryptobook/BonehShoup_0_4.pdf), 2017, §8.10.4, p. 329 (guessing probability, immediately before Theorem 8.11).
- S. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), 2012, Definition 4.7, p. 85 (collision probability); Definitions 6.7 and 6.9, pp. 171 and 173 (base-two min-entropy and the point-mass criterion).

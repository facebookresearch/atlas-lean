# Consecutive Halton points fill elementary boxes evenly

Let $b_1,\ldots,b_d\ge2$ be pairwise coprime integers, let $a_1,\ldots,a_d\ge0$ be integers, and put $m=\prod_{j=1}^db_j^{a_j}$. Then any $m$ consecutive terms of the [Halton sequence](halton-sequence.md) in the bases $b_1,\ldots,b_d$ contain exactly one point of each of the $m$ boxes

$$
\prod_{j=1}^d\bigl[\ell_jb_j^{-a_j},\,(\ell_j+1)b_j^{-a_j}\bigr),\qquad\ell_j\in\mathbb Z,\ 0\le\ell_j<b_j^{a_j}.
$$

A coordinate with $a_j=0$ is not restricted, since its interval is $[0,1)$.

## Depends on

- [Halton sequence](halton-sequence.md)

## Proof depends on

- [Chinese remainder theorem for pairwise comaximal ideals](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/operations-on-ideals/chinese-remainder-theorem-for-rings.md), for the moduli $b_1^{a_1},\ldots,b_d^{a_d}$

## Expansion

A good expansion starts by checking the statement against Niederreiter's proof at the locator below. It then has a page for the condition on the last $a$ digits of $i$ that is
equivalent to $\phi_b(i)\in[\ell b^{-a},(\ell+1)b^{-a})$, and one for the index modulo $m$.

## Sources

- The statement is derived here.
- H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional Conference Series in Applied Mathematics 63, SIAM, Philadelphia, 1992: §3.1, proof of Theorem 3.6, p. 29, for the count in blocks of consecutive points (not read; unverified).
- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): compare §2, Lemma 1, p. 3, which bounds the counts of the first points of the sequence in unions of such boxes.

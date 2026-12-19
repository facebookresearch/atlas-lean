# When a Halton sequence is uniformly distributed

Let $x_i$, $i\ge1$, be the Halton sequence in integer bases $b_1,\ldots,b_d\ge2$, with $d\ge1$. It is uniformly distributed in $[0,1)^d$ if and only if $\gcd(b_j,b_k)=1$ whenever $1\le j<k\le d$.

Here uniform distribution means that for every box $J=\prod_{j=1}^d[u_j,v_j)$ with $0\le u_j\le v_j\le1$,

$$
\lim_{n\to\infty}\frac{\#\{1\le i\le n:x_i\in J\}}{n}=\prod_{j=1}^d(v_j-u_j).
$$

## Depends on

- [Halton sequence](halton-sequence.md)
- [Star discrepancy and uniform distribution](star-discrepancy.md)

## Proof depends on

- [Radical inverse in a grid interval](radical-inverse-cell.md)
- [Chinese remainder theorem for pairwise comaximal ideals, applied in the integers](../../../../RingTheory/commutative-rings/operations-on-ideals/chinese-remainder-theorem-for-rings.md)

## Sources

- H. Faure, P. Kritzer and F. Pillichshammer, [*From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules*](https://arxiv.org/pdf/1506.03764v1), Indag. Math. 26 (2015), 760–822, author version v1, §4.2, Theorem 45 and the paragraph following it, p. 51; §2, (2)–(4) and §2.1, pp. 4–5, for the box convention and interval approximation.

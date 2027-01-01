# A Taylor coefficient bound gives convergence on a polydisc

**Lemma (Lebl, coefficient-to-convergence step in the proof of Theorem 2.6.3(i) ⇒ (ii)).** Let $n$ be a positive integer and let $f$ be holomorphic on a domain in $\mathbb C^n$ containing the origin. Write its Taylor series at the origin as $\sum_{\alpha\in\mathbb N_0^n}a_\alpha z^\alpha$, where $\mathbb N_0$ is the set of nonnegative integers and $z^\alpha=\prod_{j=1}^n z_j^{\alpha_j}$. Suppose $M>0$ and $r_1,\ldots,r_n>0$ satisfy

$$
|a_\alpha|\le M\prod_{j=1}^n r_j^{-\alpha_j}
\qquad\text{for every }\alpha\in\mathbb N_0^n.
$$

Then the series converges absolutely at every $z$ with $|z_j|<r_j$ for all $j$. Thus the open polydisc with those radii is contained in the domain of convergence of the series.

## Depends on

- [Domain of convergence of a power series at the origin](domain-of-convergence.md)

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), version 4.5 (December 9, 2026), §2.6, proof of Theorem 2.6.3(i) ⇒ (ii), pp. 100–101, the step from the Cauchy coefficient bound to convergence in the polydisc; §3.1, discussion immediately preceding Proposition 3.1.3, p. 105, for the absolute-convergence convention.

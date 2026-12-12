# A unit representation cannot be stretched at scale ℓ

The geometric obstruction behind the structure theorem: beyond a threshold growing like the cube root of the logarithm, no unit representation admits matchings that are stretched in many directions.

**Definition (stretched).** An $\ell_2^2$ set of points $v_1, \dots, v_n \in \mathbb{R}^d$ is *$(t, \gamma, \beta)$-stretched at scale $\ell$* when, for at least a $\gamma$ fraction of directions $u$, there is a partial matching $M_u$ of $\beta n$ disjoint pairs $(i_m, j_m)$ with $\lVert v_{i_m} - v_{j_m} \rVert^2 \le \ell^2$ and $\langle u, v_{i_m} - v_{j_m} \rangle \ge t \ell / \sqrt{d}$, so that each matched pair has stretch at least $t$ in the direction $u$.

**Theorem.** For all $\gamma, \beta > 0$ there is a constant $C = C(\gamma, \beta)$ such that no unit $\ell_2^2$ representation is $(t, \gamma, \beta)$-stretched at any scale $\ell$ once $t > C (\log n)^{1/3}$.

Applied with $\ell = \sqrt{\Delta}$ and $t = 2\sigma/\sqrt{\Delta}$, this gives a separation $\Delta = O(\log^{-2/3} n)$ for which the source's set-finding procedure succeeds with constant probability.

## Depends on

- [Spread representations and Δ-separated sets](delta-separated-sets-and-spread-representations.md)

## Proof depends on

None.

## Expansion

The source proves this from its matching-cover machinery: Lemma 7, whose proof occupies Section 4.2 and chains the matchings of many directions into a long path, with the covering lemmas of Section 4.1 behind it. Pages for the notion of a cover and for Lemma 7 would carry the proof.

## Sources

- S. Arora, S. Rao and U. Vazirani, "Expander flows, geometric embeddings and graph partitioning", *Journal of the ACM* 56(2) (2009), Article 5, doi:[10.1145/1502793.1502794](https://doi.org/10.1145/1502793.1502794); read in the authors' full version dated 12 April 2004, hosted at [berkeley.edu](https://people.eecs.berkeley.edu/~vazirani/pubs/arvfull.pdf), whose numbering is used and whose text was not checked against the published article: Section 3.2, Definition 4 and Theorem 5, with the application of Theorem 5 that follows it.

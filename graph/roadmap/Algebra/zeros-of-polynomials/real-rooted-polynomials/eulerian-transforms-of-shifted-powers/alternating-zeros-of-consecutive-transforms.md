# Strict interlacing for Eulerian transforms of consecutive shifted powers

Use the real-linear transformation $\mathcal A$ on $\mathbb R[t]$ sending $t^k$ to the Eulerian polynomial $A_k(t)$. Here $A_0=1$ and the coefficient of $t^j$ in $A_k$ counts permutations $\sigma\in S_k$ having exactly $j$ indices $i$ with $\sigma(i)\ge i$. In particular $A_1=t$.

Fix $q\in\mathbb R$ with $0<q\le1$ and put $P_n(t)=\mathcal A((t+q)^n)$ for $n\ge0$. Then $P_n$ **strictly interlaces** $P_{n+1}$ for every $n\ge0$. Both have only real, simple zeros. More explicitly, if the zeros of $P_n$ in increasing order are $r_1,\ldots,r_n$ and those of $P_{n+1}$ are $s_1,\ldots,s_{n+1}$, the order is

$$s_i<r_i<s_{i+1}\qquad(1\le i\le n).$$

For $n=0$ the list for $P_0=1$ is empty and $P_1=t+q$.

## Depends on

- [The Eulerian transformation with weak excedances](weak-excedance-eulerian-transform.md)
- [Real-rooted polynomials](../is-real-rooted.md)
- [Real interlacing](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/real-interlaces.md) for degrees differing by one, here with strict inequalities.

## Proof depends on

- [The first entry as an Eulerian transform](first-entry-and-the-shifted-power.md)
- [Weak interlacing within each normalized row](interlacing-of-the-normalized-rows.md)
- [Strict interlacing of the first two normalized entries](strictness-of-the-first-two-entries.md)
- Lemma 4.1 on scaling, interlacing with a multiple by $t$, and retaining a strict comparison in a sum of weak comparisons.

## Expansion

Treat $n=0$ directly. For $n\ge1$, identify $P_n$ with the first entry of row $n+1$. In the expression for $P_{n+1}$ separate the second entry of that row from the weakly interlacing terms. Check the degrees and the strict inequalities in increasing root order.

## Related results

- [Real roots under the Bell and Hermite polynomial transforms](https://github.com/facebookresearch/atlas-lean/blob/adedac895d96a82bda990b557715f92ac90f814c/graph/roadmap/Algebra/zeros-of-polynomials/real-rooted-polynomials/real-roots-under-bell-and-hermite-polynomial-transforms.md), a comparison with other polynomial transforms, not an input to the interlacing proof.

## Sources

- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://arxiv.org/pdf/2103.00890v2), §1, p. 1, and §4, Lemma 4.1, p. 7, Theorem 4.4 and its proof, pp. 8–10. The [arXiv listing](https://arxiv.org/abs/2103.00890v2) states the paper was accepted to *Transactions of the American Mathematical Society* (arXiv:2103.00890v2, listing read 19 December 2026).
- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://arxiv.org/pdf/2103.00890v1), arXiv:2103.00890v1 (1 March 2021), p. 1 and §4, Lemma 4.1 and Theorem 4.4, pp. 7–10. The earlier version has the same normalization and calculation.
- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://doi.org/10.1090/tran/8539), *Transactions of the American Mathematical Society* **375** (2022), no. 3, 1917–1931 (not read; unverified).

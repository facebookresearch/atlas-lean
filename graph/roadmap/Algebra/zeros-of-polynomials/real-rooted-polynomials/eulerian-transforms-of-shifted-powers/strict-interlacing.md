# Strict interlacing for Eulerian transforms of consecutive shifted powers

Use the real-linear transformation $\mathcal A$ on $\mathbb R[t]$ sending $t^k$ to the Eulerian polynomial $A_k(t)$. Here $A_0=1$ and the coefficient of $t^j$ in $A_k$ counts permutations $\sigma\in S_k$ having exactly $j$ indices $i$ with $\sigma(i)\ge i$. In particular $A_1=t$.

Fix $q\in\mathbb R$ with $0<q\le1$ and put $P_n(t)=\mathcal A((t+q)^n)$ for $n\ge0$. Then $P_n$ **strictly interlaces** $P_{n+1}$ for every $n\ge0$. Both have only real, simple zeros. More explicitly, if the zeros of $P_n$ in increasing order are $r_1,\ldots,r_n$ and those of $P_{n+1}$ are $s_1,\ldots,s_{n+1}$, the order is

$$s_i<r_i<s_{i+1}\qquad(1\le i\le n).$$

For $n=0$ the list for $P_0=1$ is empty and $P_1=t+q$.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Linear map](../../../modules/linear-map.md)
- [Number of excedances](../../../../Combinatorics/stirling-bell-eulerian/eulerian-numbers/associated-stirling-eulerian-numbers/excedance-count.md), with fixed points also counted in the weak-excedance Eulerian polynomial.
- [Real-rooted polynomials](../is-real-rooted.md)
- [Real interlacing](../../../../Combinatorics/polytopes-simplicial-complexes/ehrhart-polynomials-with-roots-on-the-canonical/real-interlaces.md), for the order when the degrees differ by one; the inequalities here are strict.

## Proof depends on

- Brändén–Jochemko, §4, pp. 7–8: specialize (4) to equal shifts. The bijection credited there to Steingrímsson writes the weighted sum in terms of descents and the statistic $\mathrm{bad}$. Group by the first letter and normalize the first group by $t+q$; inserting a new first letter gives (7)–(8).
- Theorem 4.3 as recalled in §4, pp. 7–9, tests the polynomial matrix in (7)–(8) by its two-by-two submatrices. The factorizations on p. 9 use $q$ and $1-q$ as nonnegative coefficients, giving an interlacing sequence of the refined polynomials.
- [Well-founded induction](../../../../Order/ordered-sets/preorders-partial-orders-and-bounds/well-founded-induction.md), for the strict step, v1 pp. 9–10. The first two normalized refinements start at $t+q$ and $t$ in size two. With $q>0$, Lemma 4.1 propagates strictness between these refinements; using that strict pair in the final sum for $P_{n+1}$ gives strict interlacing of $P_n$ and $P_{n+1}$.

## Expansion

Formalize Theorem 4.4 for successive degrees at a fixed shift, distinguishing preservation of weak interlacing by the matrix from the strict inequality that uses $q>0$.

## Related results

- [Real roots under the Bell and Hermite polynomial transforms](https://github.com/facebookresearch/atlas-lean/blob/adedac895d96a82bda990b557715f92ac90f814c/graph/roadmap/Algebra/zeros-of-polynomials/real-rooted-polynomials/real-roots-under-bell-and-hermite-polynomial-transforms.md), a comparison with other polynomial transforms, not an input to the interlacing proof.

## Sources

- Petter Brändén and Katharina Jochemko, [*The Eulerian transformation*](https://doi.org/10.1090/tran/8539), *Transactions of the American Mathematical Society* **375** (2022), no. 3, 1917–1931. Locators refer to [arXiv:2103.00890v1](https://arxiv.org/abs/2103.00890v1): p. 1 for the normalization; §4, p. 7 for the order of the roots and Lemma 4.1; Theorem 4.4 and proof, pp. 8–10, especially (7)–(8).

# Sum of root multiplicities on a finite grid

Let $F$ be a field, let $n\ge 1$ and $d\ge 0$ be integers, and let $P\in F[X_1,\ldots,X_n]$ be a nonzero polynomial of total degree at most $d$. For a multi-index $\alpha=(\alpha_1,\ldots,\alpha_n)\in\mathbb N^n$, write $|\alpha|=\sum_j\alpha_j$. The Hasse derivative $P^{(\alpha)}(X)$ is the coefficient of $Z_1^{\alpha_1}\cdots Z_n^{\alpha_n}$ in $P(X+Z)$.

At a point $a\in F^n$, the multiplicity $\operatorname{mult}(P,a)$ is the largest integer $M$ for which $P^{(\alpha)}(a)=0$ whenever $|\alpha|<M$. Equivalently, for this nonzero $P$, it is the least total degree of a nonzero term of $P(a+Z)$. A point where $P(a)\ne 0$ has multiplicity zero. The zero polynomial has infinite multiplicity by convention and is excluded from the bound.

For every finite subset $S\subseteq F$,

$$
\sum_{a\in S^n}\operatorname{mult}(P,a)\;\le\; d\,|S|^{n-1}.
$$

The sum counts orders of vanishing, not just distinct zeros. The field may have positive characteristic, and the hypothesis that $P$ is nonzero concerns the polynomial, not its values on the grid.

## Depends on

- [Field](../../../rings-and-fields/field.md), for the coefficients and grid coordinates.
- [Hasse differentiation of order $k$](../../univariate-polynomial-arithmetic/hasse-derivatives-and-taylor-expansion/definition.md), the one-variable case of coefficient extraction in $P(X+Z)$.
- [Root of multiplicity $r$](../../../../InformationTheory/error-correcting-codes/list-decoding/has-root-mult.md), for the two-variable case: multiplicity at least $r$ means the translated polynomial has no terms of total degree below $r$.

## Proof depends on

- [A polynomial over an integral domain has at most as many roots as its degree](../../../zeros-of-polynomials/roots-and-multiplicities-of-univariate-polynomia/card-roots-le-degree.md), counting multiplicities. This gives the one-variable case of Lemma 8 after identifying the order of the translate with divisibility by a power of $X-a$ (arXiv v1, p. 9).
- Dvir–Kopparty–Saraf–Sudan, Lemma 5 (v1, p. 7), bounds the loss of multiplicity under a Hasse derivative by its total order. Corollary 7 (v1, p. 8) compares multiplicity with that after restriction to a line.
- The proof of Lemma 8 (v1, p. 9, inequality (2)) uses these comparisons on each line parallel to the last coordinate axis and applies induction to the leading coefficient in that variable.

## Expansion

Formalize Lemma 8 using the translated coefficients to measure multiplicity. In the induction step, choose a Hasse derivative of the leading coefficient that does not vanish at the fixed first $n-1$ coordinates, so the resulting one-variable restriction retains its leading term.

## Related results

- Mathlib's [Schwartz–Zippel bound for total degree](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MvPolynomial/SchwartzZippel.lean#L192-L194), `MvPolynomial.schwartz_zippel_totalDegree`, bounds the fraction of grid points where a nonzero polynomial vanishes. Each zero contributes once there, regardless of its multiplicity.

## Sources

- Zeev Dvir, Swastik Kopparty, Shubhangi Saraf and Madhu Sudan, [*Extensions to the Method of Multiplicities, with Applications to Kakeya Sets and Mergers*](https://doi.org/10.1137/100783704), *SIAM Journal on Computing* **42** (2013), no. 6, 2305–2328. Locators refer to [arXiv:0901.2529v1](https://arxiv.org/pdf/0901.2529v1): Definitions 2–3, p. 6, for Hasse derivatives and multiplicity; Lemma 8 and its proof, p. 9, for the grid bound.

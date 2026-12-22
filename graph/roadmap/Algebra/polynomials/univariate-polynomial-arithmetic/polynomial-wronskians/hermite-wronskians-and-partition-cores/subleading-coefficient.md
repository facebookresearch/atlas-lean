# The subleading Hermite remainder coefficient from cell contents

Let $\lambda$ be an integer partition with $2$-core $\kappa$ and $2$-quotient $(\mu,\nu)$. Assume $d=|\mu|+|\nu|>0$. Take the monic Hermite family with $\mathrm{He}_0=1$, $\mathrm{He}_1=x$ and $\mathrm{He}_m=x\mathrm{He}_{m-1}-(m-1)\mathrm{He}_{m-2}$ for $m\ge2$. For $\ell$ positive parts of $\lambda$ in nonincreasing order, the Wronskian uses rows indexed by $n_i=\lambda_i+\ell-i$ in descending order, successive derivative orders starting at zero in the columns, and the divisor $\prod_{i<j}(n_j-n_i)$.

Let $R_\lambda$ be the monic degree-$d$ polynomial specified by $\mathrm{He}_\lambda(x)=x^{|\kappa|}R_\lambda(x^2)$. In the coefficient indexing

$$
R_\lambda(t)=\sum_{j=0}^{d} r_{\lambda,j}\,t^{d-j},\qquad r_{\lambda,0}=1,
$$

the coefficient of $t^{d-1}$ is

$$
r_{\lambda,1}=-\sum_{(i,j)\in\lambda}(j-i).
$$

The sum takes the content (column minus row) of each cell of the **whole** Young diagram of $\lambda$, with rows and columns numbered from one.

## Depends on

- [Factorization of a Hermite Wronskian at the origin](core-factorization.md), for the remainder polynomial, its degree and the normalization with decreasing indices.
- [Young's lattice](../../../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md), for the Young diagram of $\lambda$.
- [Content Sum](../../../../../AlgebraicGeometry/algebraic-curves/stable-curves-and-their-moduli/moduli-of-curves/hurwitz-and-topological-recursion/jucys-murphy-elements-and-specht-modules/content-sum.md), for the sum of the contents of the cells of $\lambda$ (the source's $c(\lambda)$, (4.21), v1 p. 19); that page numbers rows and columns from zero, which gives the same sum, since $j-i$ is unchanged when both indices shift by one.

## Proof depends on

- Bonneux–Dunning–Stevens, Proposition 4.1, (4.2) and (4.23) (v1, pp. 11, 20): the coefficient recurrence at $j=1$ uses the leading coefficient one of each smaller remainder and a signed sum over single-domino removals.
- [Hook length formula](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count-mul-prod-hook-length.md) and the degree-vector form of the hook product (2.1) (v1, p. 5), used in (4.24)–(4.26) for the tableau-count ratios of the two domino orientations.
- Bonneux–Dunning–Stevens, Lemma A.1 (v1, p. 35), applied to the distinct degree indices to identify (4.26) with the negative content sum (4.27) in the proof on pp. 20–21.

## Expansion

Formalize the coefficient of degree $d-1$ in Proposition 4.16 for $d>0$.

## Sources

- Niels Bonneux, Clare Dunning and Marco Stevens, [*Coefficients of Wronskian Hermite polynomials*](https://doi.org/10.1111/sapm.12290), *Studies in Applied Mathematics* **144** (2020), no. 3, 245–288. Locators for [arXiv:1909.03874v1](https://arxiv.org/abs/1909.03874v1): (1.1)–(1.2), p. 1; (3.2), p. 8; coefficient convention (4.1), p. 11; (4.21), p. 19; Proposition 4.16, (4.22) and proof, pp. 20–21.

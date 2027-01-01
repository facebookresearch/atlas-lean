# Factorization of a Hermite Wronskian at the origin

Use the monic Hermite polynomials $\mathrm{He}_0=1$, $\mathrm{He}_1=x$ and $\mathrm{He}_m=x\mathrm{He}_{m-1}-(m-1)\mathrm{He}_{m-2}$ for $m\ge2$. Let $\lambda=(\lambda_1,\ldots,\lambda_\ell)$ be a partition with its positive parts in nonincreasing order. Set $n_i=\lambda_i+\ell-i$ for $1\le i\le\ell$, so the degree indices are strictly **decreasing**. The normalized Wronskian is

$$
\mathrm{He}_\lambda(x)=\frac{\det\bigl[\mathrm{He}_{n_i}^{(j-1)}(x)\bigr]_{1\le i,j\le\ell}}{\prod_{1\le i<j\le\ell}(n_j-n_i)}.
$$

Here the columns use derivative orders $0$ through $\ell-1$. The denominator is the signed product in the displayed order, and $\mathrm{He}_\varnothing=1$.

Let $\kappa$ be the $2$-core of $\lambda$: remove horizontal or vertical dominoes, each time leaving a Young diagram, until none can be removed. The diagram left is a staircase, possibly empty. If $(\mu,\nu)$ is the $2$-quotient, then $d=|\mu|+|\nu|=(|\lambda|-|\kappa|)/2$ is the number of dominoes removed. Let $v$ count the vertical removals in any such sequence; its parity is independent of the sequence. Write $H(\kappa)$ for the product of all hook lengths in $\kappa$ and $H_{\rm odd}(\lambda)$ for the product of the odd hook lengths in $\lambda$, counting each cell separately. An empty product is one.

There is a monic polynomial $R_\lambda$ of degree $d$ such that

$$
\mathrm{He}_\lambda(x)=x^{|\kappa|}R_\lambda(x^2),\qquad
R_\lambda(0)=(-1)^{v+d}\frac{H_{\rm odd}(\lambda)}{H(\kappa)}\ne0.
$$

Thus the order at the origin is exactly $|\kappa|$; in particular, an empty core gives a nonzero value there.

## Depends on

- [The probabilists’ Hermite polynomials](../../../../orthogonal-polynomials/hermite-polynomials-and-gaussian-derivatives/probabilists-hermite.md), the family $\mathrm{He}_n$ (its raising recurrence agrees with the three-term recurrence used here).
- [Polynomials in one variable over a semiring](../../polynomial-ring.md) and [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), with the Hermite recurrence and signed normalization in Bonneux–Dunning–Stevens, (1.1)–(1.2) (v1, p. 1).
- [Young's lattice](../../../../../Order/lattices-boolean-algebras/young-s-lattice/young-s-lattice.md), [Skew shape](../../../../../Combinatorics/symmetric-functions-q-analogues/symmetric-functions-and-skew-young-tableaux/skew-shape.md) and [Hook length of a cell](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/hook-length.md), for sizes of diagrams, the cells removed outside the core and the hook products.
- Bonneux–Dunning–Stevens, Definition 2.2 and (2.7) (v1, pp. 6–7), for the $2$-quotient, its total size and the parity convention for the number of vertical dominoes.

## Proof depends on

- Bonneux–Dunning–Stevens, (3.1) and the staircase case in the proof of Theorem 3.1 (v1, pp. 8–9), for the domino-removal recurrence and the starting polynomial $x^{|\kappa|}$.
- Equation (3.4) and the parity of the Hermite Wronskian (v1, p. 9): the recurrence at zero gives the lower bound on vanishing order, and the parity determines the form of the remaining powers of $x$.
- [Generalized factorial matrices: decomposition, determinant and inverse](../../../../../LinearAlgebra/determinants-and-matrix-identities/generalized-factorial-matrices/pan-vandermonde-general.md), with step $1$ and nodes $n_i$, gives the signed Vandermonde leading coefficient before division in (1.1), so $\mathrm{He}_\lambda$ is monic of degree $|\lambda|$ as used in the proof of Theorem 3.1 (v1, p. 9).
- [Number of standard Young tableaux](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count.md) and the [Hook length formula](../../../../../Combinatorics/symmetric-functions-q-analogues/standard-young-tableaux-and-the-hook-length-form/syt-count-mul-prod-hook-length.md): the proof uses the predecessor sums in Young's lattice and the hook product identities (2.1), (2.8) to evaluate (3.5), giving the nonzero constant term (v1, pp. 5, 7, 9).

## Expansion

Formalize the core factorization and the signed constant term in Theorem 3.1.

## Sources

- Niels Bonneux, Clare Dunning and Marco Stevens, [*Coefficients of Wronskian Hermite polynomials*](https://doi.org/10.1111/sapm.12290), *Studies in Applied Mathematics* **144** (2020), no. 3, 245–288. Locators for [arXiv:1909.03874v1](https://arxiv.org/abs/1909.03874v1): Hermite and Wronskian conventions (1.1)–(1.2), p. 1; Definition 2.2 and (2.7)–(2.8), pp. 6–7; Theorem 3.1, (3.2)–(3.3), p. 8; Remarks 3.2–3.3 and proof, p. 9.

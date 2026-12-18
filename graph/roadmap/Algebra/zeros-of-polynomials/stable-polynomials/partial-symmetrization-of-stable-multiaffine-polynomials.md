# Partial symmetrization of stable multi-affine polynomials

Let $f\in\mathbb C[z_1,\ldots,z_n]$ have degree at most one in each variable. Suppose $f(z)\ne0$ whenever $\operatorname{Im}z_j>0$ for every $j$. Choose two distinct indices and let $\tau$ interchange them, fixing all other indices. For each real $\theta\in[0,1]$, the polynomial

$$
T_{\tau,\theta}f(z)=\theta f(z)+(1-\theta)f(z_{\tau(1)},\ldots,z_{\tau(n)})
$$

is stable: it too is nonzero on the product of the open upper half-planes.

In the complex-measure formulation of Borcea, Brändén and Liggett, the points of the finite sample space are the subsets $S\subseteq[n]=\{1,\ldots,n\}$. A complex measure with mass $c_S$ at $S$ has generating polynomial $f(z)=\sum_{S\subseteq[n]}c_S\prod_{j\in S}z_j$. Every multi-affine polynomial has this form. The displayed polynomial is the generating polynomial of $\theta\mu+(1-\theta)\tau(\mu)$, where $\tau(\mu)$ permutes the subset masses by $S\mapsto\tau(S)$. The masses need not be nonnegative or sum to one.

## Depends on

- [Stable polynomials](is-stable.md), for the zero-free condition with complex coefficients.
- [Transposition](../../../GroupTheory/permutation-groups/symmetric-groups/cycles-and-transpositions/transposition.md), for the permutation of the variables and of the subsets indexing their squarefree monomials.
- Borcea–Brändén–Liggett, §2.1, (1), (3) and Remark 2.1 (v2, pp. 5–6), for the correspondence between coefficients and masses, and its use with complex measures.

## Proof depends on

- [Real stable polynomials](is-real-stable.md). After fixing the other variables in the open upper half-plane, the authors first treat the operator on real bivariate multi-affine polynomials using the coefficient criterion from Theorem 4.1 (v2, pp. 21, 30).
- The multivariate Obreschkoff theorem (Theorem 4.21, v2, p. 29) relates the real linear combinations of two real polynomials to stability of a complex combination. The proof on p. 30 uses the diagonal specialization, which is unchanged by the swap, to select the required sign.
- The multivariate Hurwitz theorem on limits of nonvanishing polynomials, as invoked on p. 30, supplies the passage from strict stability to stability after translating the variables by a positive imaginary increment.

## Expansion

Formalize the variable swap and its weighted average in Theorem 4.20, using the open upper half-plane convention.

## Sources

- Julius Borcea, Petter Brändén and Thomas M. Liggett, [*Negative dependence and the geometry of polynomials*](https://doi.org/10.1090/S0894-0347-08-00618-8), *Journal of the American Mathematical Society* **22** (2009), no. 2, 521–567. Locators for [arXiv:0707.2340v2](https://arxiv.org/pdf/0707.2340v2): generating polynomials, §2.1, p. 5; (3) and Remark 2.1, p. 6; Definition 2.9, p. 9; Theorem 4.20, p. 29, and its polynomial formula and proof, p. 30.

# How much cancellation can occur in a sum of shifted powers?

Let $K$ be a field of characteristic zero. Fix $u,v\in K$ with $uv\ne0$, a positive integer $\ell$, coefficients $a_1,\ldots,a_\ell\in K$ and nonnegative integer exponents $\alpha_j,\beta_j$. Index the terms so that $\alpha_1\le\cdots\le\alpha_\ell$. If

$$P(X)=\sum_{j=1}^{\ell}a_j X^{\alpha_j}(uX+v)^{\beta_j}$$

is not the zero polynomial, its order at zero satisfies

$$\operatorname{ord}_0(P)\le\max_{1\le j\le\ell}\left\{\alpha_j+\binom{\ell+1-j}{2}\right\}.$$

Here $\operatorname{ord}_0(P)$ is the greatest $r$ such that $X^r\mid P$. The summands need not be linearly independent. The bound does not depend on the $\beta_j$.

## Depends on

- [Polynomials in one variable over a semiring](../../polynomial-ring.md)
- [Field theory reading route](../../../../../FieldTheory/extensions-and-closure/field-theory-reading-route.md), under Prerequisites, for characteristic zero.

## Proof depends on

- [Order at zero of a Wronskian of shifted powers](upper-bound-for-the-shifted-power-wronskian.md)
- [Wronskian of a finite family of polynomials](../polynomial-wronskian.md), for the column of derivatives of a linear combination. Replacing a column by that combination scales the determinant by the corresponding coefficient.
- [Leibniz formula for the determinant](../../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for Lemma 2.4 (v2, pp. 5–6): in each nonzero determinant term the derivative orders total $\binom{\ell}{2}$, and whenever $f^{(i)}\ne0$ one has $\operatorname{ord}_0(f^{(i)})\ge\operatorname{ord}_0(f)-i$.
- [Extending a linearly independent set within a larger set](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-linear-indep-on-extension.md), to express a nonzero sum using an independent subfamily. For $d$ retained terms with first index $j$, one has $d\le\ell+1-j$.
- For an independent subfamily with nonzero coefficients and large enough exponents, the column replacement and Lemmas 2.4–2.5 bound the order by the first retained $\alpha_j$ plus $\binom{d}{2}$. To remove the lower limits on exponents, the proof multiplies the whole sum by $X^\ell(uX+v)^\ell$: this increases both its order and every $\alpha_j$ by $\ell$ (v2, p. 7).
- [Lower bound on the order at zero of a polynomial Wronskian](wronskian-order-lower-bound.md)
- [Order at zero of an independent sum of shifted powers](independent-shifted-power-sum-order.md)

## Expansion

The Wronskian lower bound and the independent-family estimate cover Lemma 2.4 and equation (1) in the proof of Theorem 2.1. To obtain equation (2), restrict to an independent subfamily, discard terms with zero coefficients in that representation, and compare the retained term count with the number of original indices from the first retained index onward. Then remove the exponent lower bounds by multiplying by $X^\ell(uX+v)^\ell$ and subtracting the resulting increase of $\ell$ in the order at zero (arXiv v2, p. 7).

## Related results

- [Wronskian of a family of monomials](https://github.com/facebookresearch/atlas-lean/blob/7fd83945c53b3a77d0a0483a1e934fd63427c535/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-wronskians/wronskian-of-a-family-of-monomials.md)

## Sources

- Arkadev Chattopadhyay, Bruno Grenet, Pascal Koiran, Natacha Portier and Yann Strozecki, [*Computing the multilinear factors of lacunary polynomials without heights*](https://doi.org/10.1016/j.jsc.2020.04.013), *Journal of Symbolic Computation* 104 (2021), 183–206. Locators in the authors’ [arXiv:1311.5694v2](https://arxiv.org/abs/1311.5694v2): §2 and Theorem 2.1, p. 5; Lemmas 2.4–2.5, pp. 5–6; proof of Theorem 2.1, including (1)–(2), p. 7.

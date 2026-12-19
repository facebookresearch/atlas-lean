# Normalization and even shifts of refinement coefficients

Let $(V_j)_{j\in\mathbb Z}$ be a multiresolution approximation of $L^2(\mathbb R)$. Let $\varphi\in L^1(\mathbb R)\cap L^2(\mathbb R)$ be a scaling function whose integer translates form an orthonormal basis of the approximation space $V_0$. Suppose its two-scale relation is

$$\varphi(x)=\sum_{k\in\mathbb Z}c_k\varphi(2x-k)$$

with real coefficients, only finitely many of them nonzero. Normalize $\int_{\mathbb R}\varphi(x)\,dx=1$ and $\int_{\mathbb R}|\varphi(x)|^2\,dx=1$. Then

$$
\sum_k c_k=2,\qquad \sum_k c_k^2=2,\qquad \sum_k c_k c_{k-2j}=0\quad (j\in\mathbb Z\setminus\{0\}).
$$

## Depends on

- [Multiresolution approximation of $L^2(\mathbb{R})$](../is-multiresolution-approximation.md)
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Bochner integral](../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): integration of each term after the substitution $y=2x-k$ gives one half of the integral of the scaling function.
- [Scaling function of a multiresolution approximation](../exists-scaling-function.md): dyadic dilation of the given translate basis gives the normalized fine-scale basis. For nonzero $j$, applying orthogonality to the refinement expansions of $\varphi$ and $\varphi(\cdot-j)$ gives (7.61).
- [Orthogonal vectors summing to a unit vector](../../../../hilbert-spaces/vector-identities-and-inequalities/pythagoras-for-finitely-many-pairwise-orthogonal/sum-norm-sq-eq-one-of-norm-sum-eq-one.md): apply finite Parseval to the orthogonal summands $c_k\varphi(2\cdot-k)$ of the unit vector $\varphi$ in (7.57); their squared norms are $c_k^2/2$, giving (7.60).

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 7](https://www.math.ucdavis.edu/~hunter/book/ch7.pdf#page=33), §7.6, Definition 7.15, (7.51)–(7.55), pp. 178–179; (7.57) and the normalization on p. 180; (7.59)–(7.61) on p. 181.

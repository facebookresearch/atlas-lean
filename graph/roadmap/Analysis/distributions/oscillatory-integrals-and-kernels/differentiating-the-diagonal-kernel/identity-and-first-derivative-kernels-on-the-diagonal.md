# Identity and first derivative kernels on the diagonal

On $\mathbb R^d$, $d\ge1$, use the distributional kernel convention $K_L(v\otimes u)=(Lu)(v)$ for real compactly supported smooth tests, where $(v\otimes u)(x,y)=v(x)u(y)$. The first variable is the output coordinate. Define the diagonal delta $D=\delta(x-y)$ by $D(\Phi)=\int_{\mathbb R^d}\Phi(x,x)\,dx$. Then the identity on tests, regarded as a map into distributions, has kernel $D$, and for each coordinate $j$,

$$K_{\partial_j}=\partial_{x_j}D=-\partial_{y_j}D.$$

Thus differentiating on the input side introduces a minus sign, even though the identity kernel itself is unchanged by exchanging the variables.

## Depends on

- [Convergence of test functions](../../spaces-of-test-functions/convergence-of-test-functions.md)

## Proof depends on

- [Schwartz kernel theorem](../schwartz-kernel-theorem.md): the diagonal trace integral defines a distribution (on each compact support it is bounded by a constant times the supremum norm). On a product test it is $\int vu$, so uniqueness identifies the identity kernel. The same uniqueness permits checking the derivative kernel on product tests.
- [The full derivative of a distribution](../../distributional-derivatives/exists-fderiv-distribution.md): the output derivative on a product test gives $-\int (\partial_jv)u$; the negative input derivative gives $\int v\partial_j u$.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the integral of $\partial_j(vu)$ along a coordinate line is zero, since the product is compactly supported. Expanding this derivative gives the required sign change.
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/iterated-integrals/product-integral-as-an-iterated-integral.md): the product and its derivatives have compact support, so integrating the coordinate-line identity over the remaining variables yields integration by parts on the full space.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=351), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.1, Theorem 11.3.1, (11.3.2), pp. 340–341, and Example 11.3.1(b)–(c), p. 341. For the sign in distributional differentiation see Definition 11.1.8, (11.1.9), p. 334.

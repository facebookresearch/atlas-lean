# Identity and first derivative kernels on the diagonal

On $\mathbb R^d$, $d\ge1$, use the distributional kernel convention $K_L(v\otimes u)=(Lu)(v)$ for real compactly supported smooth tests, where $(v\otimes u)(x,y)=v(x)u(y)$. The first variable is the output coordinate. Define the diagonal delta $D=\delta(x-y)$ by $D(\Phi)=\int_{\mathbb R^d}\Phi(x,x)\,dx$. Then the identity on tests, regarded as a map into distributions, has kernel $D$, and for each coordinate $j$,

$$K_{\partial_j}=\partial_{x_j}D=-\partial_{y_j}D.$$

Thus differentiating on the input side introduces a minus sign, even though the identity kernel itself is unchanged by exchanging the variables.

## Depends on

- [The full derivative of a distribution](../../distributional-derivatives/exists-fderiv-distribution.md): the kernels use distributional coordinate derivatives.
- [Convergence of test functions](../../spaces-of-test-functions/convergence-of-test-functions.md): continuity on tests is part of the distribution hypothesis.
- [Test function on an open set](../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md): use real smooth compactly supported tests, on $\mathbb R^d$ for $u,v$ and on $\mathbb R^{2d}$ for $\Phi$.

## Proof depends on

- [Convergence of test functions](../../spaces-of-test-functions/convergence-of-test-functions.md): on tests supported in a compact set $C\subset\mathbb R^{2d}$, the diagonal functional satisfies $|D(\Phi)|\le |\pi_1 C|\,\|\Phi\|_\infty$, where the factor $|\pi_1 C|$ is the Lebesgue measure of the projection onto the first factor. This order-zero estimate on every compact-support step gives continuity in the test-function topology.
- [Schwartz kernel theorem](../schwartz-kernel-theorem.md): on a product test $D(v\otimes u)=\int v(x)u(x)\,dx$, the pairing of the regular distribution induced by $u$ with $v$. The uniqueness clause identifies the identity kernel and lets us test the derivative kernels on such products.
- [The full derivative of a distribution](../../distributional-derivatives/exists-fderiv-distribution.md): the output derivative on a product test gives $-\int (\partial_jv)u$; the negative input derivative gives $\int v\partial_j u$.
- [Integration by parts on `ℝⁿ`](../../../../Probability/stochastic-calculus/fokker-planck-equation/integral-mul-pderiv-eq-neg.md): compact support gives $-\int(\partial_jv)u=\int v\,\partial_ju$. Thus the output derivative and the negative input derivative have the same pairing with every $v\otimes u$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=351), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §11.3.1, Theorem 11.3.1, (11.3.2), pp. 340–341, and Example 11.3.1(b)–(c), p. 341. For the sign in distributional differentiation see Definition 11.1.8, (11.1.9), p. 334.

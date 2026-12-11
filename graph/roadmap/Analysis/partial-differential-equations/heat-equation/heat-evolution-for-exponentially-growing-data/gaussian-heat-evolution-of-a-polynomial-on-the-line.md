# Gaussian heat evolution of a polynomial on the line

Let $q$ be a real polynomial in one variable. Write $q^{(m)}$ for its $m$-th derivative, with $q^{(0)}=q$. The unique polynomial in $(x,t)\in\mathbb R^2$ that satisfies $u_t=u_{xx}$ and $u(x,0)=q(x)$ is

$$
u(x,t)=\sum_{k\geq 0}\frac{t^k}{k!}\,q^{(2k)}(x).
$$

Only finitely many derivatives in the sum are nonzero. For $x\in\mathbb R$ and $t>0$, the same solution is given by the convergent integral

$$
u(x,t)=\frac{1}{\sqrt{4\pi t}}\int_{\mathbb R}\exp\!\left(-\frac{(x-y)^2}{4t}\right)q(y)\,dy.
$$

## Depends on

- [Polynomials in one variable over a semiring](../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Gaussian solution of the diffusion equation on the line](../fick-diffusion/gauss.md)
- [Heat convolution](../heat-convolution.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Expansion

Attach the comparison of the coefficients of powers of time in (16)–(17), and the identification with Gaussian convolution in Remark 3.8, in Tsai, §3.1, pp. 4–5.

## Sources

- Dong-Ho Tsai, [*PDE Teaching for Spring, 2023*](https://www.math.nthu.edu.tw/~dhtsai/Lecture-notes-on-parabolic-equation-2023-6-3.pdf#page=4), revised June 3, 2023, §3.1, printed pp. 4–5. Equation (16) and the polynomial ansatz specify the data and the one-dimensional equation. Equation (17) and the paragraph after it give the even-derivative coefficients, termination and uniqueness among polynomial solutions. [Remark 3.8, (22), p. 5](https://www.math.nthu.edu.tw/~dhtsai/Lecture-notes-on-parabolic-equation-2023-6-3.pdf#page=5), identifies this solution with the Gaussian integral at positive times and states its convergence for polynomial data.

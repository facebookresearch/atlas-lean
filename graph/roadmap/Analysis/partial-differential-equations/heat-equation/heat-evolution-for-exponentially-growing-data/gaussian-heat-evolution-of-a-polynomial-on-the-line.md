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
- [Heat-kernel solution](../heat-solution.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Derivative of a polynomial function via formal partial derivatives](../../../approximation-theory/polynomial-approximation-with-derivatives-in-sev/has-fderiv-at-mv-polynomial-eval.md): write the space-time polynomial as $\sum_k p_k(x)t^k$. Matching coefficients gives $p_0=q$ and $(k+1)p_{k+1}=p_k''$, so induction determines every coefficient. Conversely these coefficients satisfy the equation.
- [High-order partial derivatives of a homogeneous polynomial vanish](../../../../Algebra/polynomials/multivariate-polynomials/multivariate-polynomials-and-their-coefficients/partial-derivatives-of-homogeneous-polynomials/iterate-pderiv-eq-zero-of-lt.md): apply the one-variable case to each of the finitely many monomials of $q$; thus $q^{(2k)}$ eventually vanishes. For zero data every coefficient is zero directly.
- [Integrability against the time-one Gaussian after an affine change](integrable-heat-kernel-mul-affine.md): for $t>0$ rescale $y=x-\sqrt{t}\,z$. The datum is continuous with at most exponential growth, so the convolution is an ordinary convergent integral.
- [Uniqueness of the Gaussian heat solution in the exponential-growth class](../eq-heat-solution-of-exp-growth.md): on every strip $0\le t\le T$ the displayed polynomial is a classical solution bounded by $C_T(1+|x|)^m$, where $m=\deg q$ for $q\ne0$ and one may take $m=0$ for $q=0$, hence by an exponential in $|x|$. Apply the linked theorem with diffusivity one to identify it with the convolution at positive times.

## Sources

- Dong-Ho Tsai, [*PDE Teaching for Spring, 2023*](https://www.math.nthu.edu.tw/~dhtsai/Lecture-notes-on-parabolic-equation-2023-6-3.pdf#page=4), revised June 3, 2023, §3.1, printed pp. 4–5. Equation (16) and the polynomial ansatz specify the data and the one-dimensional equation. Equation (17) and the paragraph after it give the even-derivative coefficients, termination and uniqueness among polynomial solutions. [Remark 3.8, (22), p. 5](https://www.math.nthu.edu.tw/~dhtsai/Lecture-notes-on-parabolic-equation-2023-6-3.pdf#page=5), identifies this solution with the Gaussian integral at positive times and states its convergence for polynomial data.

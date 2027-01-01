# Orthonormal normalization of shifted Jacobi polynomials

For $a,b>0$, let $Q_n^{(a,b)}$ be the canonical
`Polynomial.shiftedJacobi a b n`, normalized by $Q_n(0)=1$:
$Q_n(x)=\sum_{k=0}^n(-1)^k\binom nk(n+a+b-1)_{(k)}x^k/a_{(k)}$.
Here $u_{(k)}=u(u+1)\cdots(u+k-1)$ and $u_{(0)}=1$.
Its positive-leading-coefficient, Beta-orthonormal normalization is

$$R_n^{(a,b)}(x)=(-1)^n c_n\frac{a_{(n)}}{n!}Q_n^{(a,b)}(x),
\qquad c_0=1,\qquad
c_n=\sqrt{\frac{(2n+a+b-1)(a+b)_{(n-1)}n!}{a_{(n)}b_{(n)}}}
\quad(n\ge1).$$

The separate value at $n=0$ includes $a+b=1$; no negative-index
rising factorial is needed. Equivalently
$R_n(x)=c_nP_n^{(b-1,a-1)}(2x-1)$ in the classical Jacobi convention.
For $Y\sim\mathrm{Beta}(a,b)$,
$\mathbb E[R_m(Y)R_n(Y)]=\delta_{mn}$.
The unnormalized weight is $x^{a-1}(1-x)^{b-1}$; its integral is
$B(a,b)$, so orthonormality is with respect to the **probability** weight.

The polynomials satisfy

$$x(1-x)R_n''+(a-(a+b)x)R_n'=-n(n+a+b-1)R_n.$$

For example $R_0=1$ and
$R_1(x)=\sqrt{(a+b+1)/(ab)}\,((a+b)x-a)$.
For $a=b=1$, $R_n(x)=\sqrt{2n+1}\,P_n(2x-1)$ with classical Legendre
$P_n$. For $a=b=2$, $R_n$ is
$(-1)^n\sqrt{2(2n+3)/(3(n+1)(n+2))}\,C_n^{(3/2)}(1-2x)$.
In particular
$\int_0^1x(1-x)C_n^{(3/2)}(1-2x)^2\,dx=(n+1)(n+2)/(4(2n+3))$.

## Expansion

The classical Jacobi formula fixes the convention for the change of variable, and the Beta density distinguishes the probability weight from the unnormalized weight. The degree-zero squared weighted $L^2$ norm is $B(a,b)$, so its probability norm is $1$ and the positive normalization is $c_0=1$, including when $a+b=1$.

The remaining steps are:

- Establish the shifted Jacobi differential equation in the convention with drift $a-(a+b)x$. Multiplication by the normalization constant leaves the equation unchanged.
- Establish orthogonality for distinct degrees with respect to the Beta probability weight.
- Establish the unnormalized squared norm of $Q_n$ for every $n\ge 1$. Dividing by $B(a,b)$ must give $\mathbb E[Q_n(Y)^2]=n!b_{(n)}/((2n+a+b-1)(a+b)_{(n-1)}a_{(n)})$. Check the change from the explicit $Q_n$ to the classical Jacobi convention and the scaling to the positive-leading-coefficient $R_n$.
- For $a=b=1$, establish the shifted Legendre identification and the value at $x=1$ in the stated normalization.
- For $a=b=2$, establish the conversion to Gegenbauer polynomials of index $3/2$, including the sign, scale factor, and squared norm against $x(1-x)\,dx$.

## Depends on

- [Classical Jacobi polynomial](classical-jacobi-polynomial.md)
- [Beta measure on the real line](../../../../../Probability/distributions/continuous/beta-laws-and-order-statistics/beta-measure.md)

## Proof depends on

- [Norm of the degree-zero shifted Jacobi polynomial](../../../../../Analysis/special-functions/elementary-transcendental-functions/shifted-jacobi-and-gegenbauer-polynomials/integral-shifted-jacobi-zero-sq.md)

## Sources

- R. C. Griffiths and D. Spanò, *Diffusion processes and coalescent trees* (2010), <https://arxiv.org/abs/1003.4650>, Section 1, (1.2)–(1.5), for the classical-to-orthonormal normalization. The degree-zero case is stated separately here.

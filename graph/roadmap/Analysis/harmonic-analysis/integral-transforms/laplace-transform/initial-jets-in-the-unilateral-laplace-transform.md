# Initial jets in the unilateral Laplace transform

Let $n\ge2$ be an integer and $u\in C^n([0,\infty);\mathbb C)$, with derivatives at zero taken from the right. Suppose $|u^{(j)}(t)|\le M e^{at}$ for $0\le j\le n$ and $t\ge0$, where $M\ge0$ and $a\in\mathbb R$. The first $n$ initial values are the coefficients of the polynomial

$$
B_n(p)=\sum_{j=0}^{n-1}u^{(j)}(0+)\,p^{n-1-j}.
$$

For $\operatorname{Re}p>a$, this polynomial is exactly the correction in the one-sided Laplace transform:

$$
\mathcal L[u^{(n)}](p)=p^n\mathcal L[u](p)-B_n(p).
$$

The same coefficients describe the boundary term in physical space. Write $E$ for extension by zero from the positive half-line, $D$ for distributional differentiation on $\mathbb R$, and $\delta_0$ for the unit point mass at zero. Then

$$
D^n(Eu)-E(u^{(n)})=B_n(D)\delta_0=\sum_{j=0}^{n-1}u^{(j)}(0+)\,D^{n-1-j}\delta_0.
$$

In particular, the discrepancies $p^n\mathcal L[u](p)-\mathcal L[u^{(n)}](p)$ at any $n$ distinct points of the half-plane determine all $n$ initial values. They are all zero exactly when $D^n(Eu)=E(u^{(n)})$, equivalently when $u(0+),\ldots,u^{(n-1)}(0+)$ are all zero.

## Depends on

- [The one-sided Laplace transform](laplace.md): here $\mathcal L[v](p)=\int_0^\infty e^{-pt}v(t)\,dt$ is an absolutely convergent integral on the stated half-plane; the assigned value at the single point $t=0$ does not change it.

## Proof depends on

- [Convergence of the Laplace transform under an exponential bound](laplace-convergent-of-norm-le-exp.md): each integrand $e^{-pt}u^{(j)}(t)$ is bounded in modulus by $M e^{-(\operatorname{Re}p-a)t}$, which is integrable and tends to zero at infinity.
- [Laplace transform of a derivative](laplace-transform-of-a-derivative.md): for $0\le j<n$, integration by parts on $[0,T]$ gives $\int_0^T e^{-pt}u^{(j+1)}(t)\,dt=e^{-pT}u^{(j)}(T)-u^{(j)}(0+)+p\int_0^T e^{-pt}u^{(j)}(t)\,dt$. The term at $T$ tends to zero. Iterating the resulting relation $L_{j+1}=pL_j-u^{(j)}(0+)$, where $L_j=\mathcal L[u^{(j)}](p)$, gives $L_n=p^n L_0-B_n(p)$.
- [The full derivative of a distribution](../../../distributions/distributional-derivatives/exists-fderiv-distribution.md): for any smooth compactly supported test function $\varphi$, $(D(Ev))(\varphi)=-\int_0^\infty v(t)\varphi^\prime(t)\,dt=\int_0^\infty v^\prime(t)\varphi(t)\,dt+v(0+)\varphi(0)$. Apply this identity successively to $v=u,u^\prime,\ldots,u^{(n-1)}$: differentiation raises the order of each existing point-mass derivative by one, and the new term is always $u^{(j)}(0+)\delta_0$. This proves the distributional formula. To read its coefficients without applying a distribution to a noncompact test function, take a smooth compactly supported cutoff equal to one near zero and multiply it by $e^{-pt}$ for real $p>a$. On this test, $D^k\delta_0$ has value $(-1)^k(-p)^k=p^k$, so a zero boundary distribution forces $B_n(p)=0$ for every such $p$.
- [A polynomial over an integral domain has at most as many roots as its degree](../../../../Algebra/zeros-of-polynomials/card-roots-le-degree.md): two polynomials of degree at most $n-1$ agreeing at $n$ distinct points are identical, since their difference cannot have that many roots unless it is zero. Hence the sampled discrepancies uniquely determine $B_n$ and its coefficients. The zero polynomial is equivalent to vanishing of every initial value, which also makes the displayed boundary distribution zero.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=203), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 5.2.B, “Laplace transform,” (5.2.B.10), printed p. 193, for the first distributional derivative of the zero extension and its boundary atom. The higher-order boundary formula, the unilateral transform identity and recovery of the initial jet are deductions here by differentiation, integration by parts and polynomial uniqueness.

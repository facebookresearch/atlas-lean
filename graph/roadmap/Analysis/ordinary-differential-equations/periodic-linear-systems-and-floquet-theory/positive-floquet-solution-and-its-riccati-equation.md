# For a nonnegative periodic locally integrable potential with monodromy trace above two, $y''=qy$ has a positive Floquet solution whose logarithmic derivative is a periodic solution of the Riccati equation

Let $L>0$ and let $q:\mathbb R\to\mathbb R$ be $L$-periodic and locally integrable. Solutions of $y''=qy$ are functions with $y$ and $y'$ locally absolutely continuous and the equation holding almost everywhere. Let $A_q$ be the matrix mapping $(y(0),y'(0))$ to $(y(L),y'(L))$ for every solution, and write $D(q)=\operatorname{tr}A_q$. Assume $q\ge0$ almost everywhere and $D(q)>2$, and let $\gamma(q)=L^{-1}\log\rho(A_q)$, where $\rho$ is the spectral radius.

**Lemma.**

1. $\gamma(q)>0$, and there is a solution $y>0$ of $y''=qy$ with $y(x+L)=e^{L\gamma(q)}y(x)$ for every real $x$, unique up to a positive factor.
2. The function $p=y'/y$ is $L$-periodic and locally absolutely continuous, satisfies $p'+p^2=q$ almost everywhere, and has $\int_0^Lp(x)\,dx=L\gamma(q)$ and $\int_0^Lp(x)^2\,dx=\int_0^Lq(x)\,dx$.

## Depends on

- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/periodic-schrodinger-floquet-monodromy.md), with $a=L$, $E=0$, $V=q$ and $\hbar^2/(2m)=1$, for the matrix $A_q$, its trace and its unit determinant.

## Proof depends on

- [One-dimensional Bloch–Floquet theorem and band criterion](../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/bloch-floquet-theorem-one-dimensional.md), for the distinct real eigenvalues $\lambda_\pm$ with $|\lambda_+|>1>|\lambda_-|=|\lambda_+|^{-1}$ when the trace exceeds $2$ in absolute value.
- [Sturm–Liouville initial data at an interior point](../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/initial-data-at-an-interior-point.md), for uniqueness of solutions with given Cauchy data.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md), for integrals of derivatives of absolutely continuous functions.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.

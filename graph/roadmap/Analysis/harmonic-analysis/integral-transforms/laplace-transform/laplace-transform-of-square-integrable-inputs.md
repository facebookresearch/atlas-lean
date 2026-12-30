# Laplace transform of square-integrable inputs

For $f\in L^2(0,\infty;\mathbb C)$ let $F(s)=\int_0^\infty e^{-st}f(t)\,dt$ on the half-plane $\operatorname{Re}s>0$. Let $\langle g,f\rangle=\int_0^\infty\overline{g(t)}f(t)\,dt$ be the inner product of $L^2(0,\infty;\mathbb C)$.

1. The integral converges absolutely, $F$ is holomorphic on $\operatorname{Re}s>0$, and for every $k\ge0$

    $$
    F^{(k)}(s)=\int_0^\infty(-t)^ke^{-st}f(t)\,dt .
    $$

2. For $\operatorname{Re}z>0$ and $k\ge0$ the function $\kappa_{z,k}(t)=(-t)^ke^{-\bar zt}$ is in $L^2(0,\infty;\mathbb C)$, and

    $$
    F^{(k)}(z)=\langle\kappa_{z,k},f\rangle,\qquad\|\kappa_{z,k}\|_2^2=\frac{(2k)!}{(2\operatorname{Re}z)^{2k+1}} .
    $$

    So $|F(z)|\le\|f\|_2/\sqrt{2\operatorname{Re}z}$, with equality for $f=\kappa_{z,0}$.
3. For $\operatorname{Re}a>0$ and $k\ge0$ the Laplace transform of $t\mapsto t^ke^{-\bar at}$ is $\dfrac{k!}{(s+\bar a)^{k+1}}$.

## Depends on

- [The one-sided Laplace transform](laplace.md)
- [Holomorphic function](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Holomorphic parameter integrals with a local integrable majorant](../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/holomorphic-integrals-with-local-measure-majorants.md)
- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md), for the derivatives
- $\int_0^\infty t^ke^{-wt}\,dt=k!/w^{k+1}$ for $\operatorname{Re}w>0$ (`Complex.integral_cpow_mul_exp_neg_mul_Ioi_of_re_pos` in the library module `MathlibExt.Analysis.SpecialFunctions.Gamma.ComplexLaplace`, with the exponent $k+1$ and $\Gamma(k+1)=k!$), for the norm and for item 3

## Expansion

Compare items 1 and 2 with the half-plane form of the theorem of Paley and Wiener in the book cited below.

## Sources

- J. R. Partington, *Nearly Invariant Subspaces and their Applications*, Cambridge University Press, 2026, §1.1, (1.3), p. 4, and (1.8), p. 5: background, for the Laplace transform on $L^2(0,\infty)$ and the evaluation kernel.
- The three items in this form and their proofs are derived here.

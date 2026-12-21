# Rank-one asymptotics for repeated Volterra integration

Let $(Vf)(x)=\int_0^x f(y)\,dy$ on complex $L^2(0,1)$. For each integer $n\ge1$ define the rank-one map

$$
 (R_nf)(x)=n x^{n-1}\int_0^1(1-y)^{n-1}f(y)\,dy.
$$

Then the Hilbert–Schmidt and operator norms satisfy

$$
 \|n!V^n-R_n\|_{\rm op}\le\|n!V^n-R_n\|_{\rm HS}
 \le\frac{n}{(2n-1)\sqrt{2n}},\qquad \|R_n\|_{\rm op}=\frac{n}{2n-1}.
$$

In particular $n!\,\|V^n\|_{\rm op}\to1/2$, even though $n!V^nf\to0$ in $L^2$ for every fixed $f$. On an interval of length $L>0$, integration $V_L$ from its left endpoint satisfies $n!L^{-n}\|V_L^n\|_{\rm op}\to1/2$.

## Depends on

- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): all input and output norms are for Lebesgue measure. Operator norm optimizes over all unit inputs separately for each iterate; strong convergence instead keeps the input fixed.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): repeated integration gives the kernel $K_n(x,y)=n(x-y)^{n-1}\mathbf1_{0<y<x<1}$ for $n!V^n$. Indeed the first iterate has kernel $\mathbf1_{y<x}$, and integrating $(s-y)^{n-1}/(n-1)!$ over $y<s<x$ gives $(x-y)^n/n!$. Interchanging integrals is justified since $f\in L^1(0,1)$ and these simplex kernels are bounded for fixed $n$.
- [Operators determined by square-integrable kernels](../../square-integrable-kernels/operators-and-kernel-norms.md): write $J_n(x,y)=nx^{n-1}(1-y)^{n-1}$ for the kernel of $R_n$. On the triangle $0\le x-y\le x(1-y)$, so $0\le K_n\le J_n$ on the square up to null sets, including $n=1$. Direct integration gives $\|J_n\|_2^2=n^2/(2n-1)^2$ and $\|K_n\|_2^2=n^2/[(2n-1)2n]$. The pointwise bound $(J_n-K_n)^2\le J_n^2-K_n^2$ and the kernel norm identity give the displayed estimate. By Cauchy–Schwarz, with equality on the normalized input proportional to $(1-y)^{n-1}$, $\|R_n\|_{\rm op}=n/(2n-1)$. The reverse triangle inequality now gives the norm limit. For strong convergence let $v_n(y)=\sqrt{2n-1}(1-y)^{n-1}$. This is a unit vector with squared mass $(1-\delta)^{2n-1}$ on $[\delta,1]$, $0<\delta<1$. For fixed $f$, the absolute pairing is bounded by $\|f\mathbf1_{(0,\delta)}\|_2+\|f\|_2(1-\delta)^{n-1/2}$. First let $n\to\infty$ and then $\delta\downarrow0$. Thus $\|R_nf\|_2=(n/(2n-1))|\langle v_n,f\rangle|\to0$, and the operator error transfers this to $n!V^n$. Finally the unitary substitution $f\mapsto\sqrt L\,f(a+Lx)$ from $L^2(a,a+L)$ onto $L^2(0,1)$ turns $V_L$ into $LV$, proving the rescaling.

## Related topics

- [Singular system of Volterra integration on an interval](singular-system-on-an-interval.md): gives the singular system of the first integration operator; its singular values cannot simply be raised to powers to compute these iterate norms.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=221), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.2, (6.1.17), printed p. 211, for the integral kernel of repeated integration from a fixed endpoint. The separable kernel bound, the asymptotic norm constant and the contrast with convergence on a fixed input are deductions here, not claims of (6.1.17).

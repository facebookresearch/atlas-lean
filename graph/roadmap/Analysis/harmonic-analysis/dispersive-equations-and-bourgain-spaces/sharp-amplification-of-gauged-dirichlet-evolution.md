# Sharp small-time amplification of weighted Dirichlet Schrödinger evolution

Let $L>0$, $I=(0,L)$ and $H=L^2(I;\mathbb C)$ with Lebesgue measure. Write $H_0$ for the nonnegative Dirichlet Laplacian on $I$: with $e_j(x)=\sqrt{2/L}\sin(j\pi x/L)$ for $j\ge1$, it is $H_0f=\sum_{j\ge1}(j\pi/L)^2\langle e_j,f\rangle e_j$ on $D(H_0)=\{f\in H:\sum_{j\ge1}(j\pi/L)^4|\langle e_j,f\rangle|^2<\infty\}$. For a bounded real measurable potential $V$, set $H_V=H_0+M_V$ on $D(H_0)$, where $M_a$ denotes multiplication by $a$; this operator is self-adjoint, and $e^{-itH_V}$ denotes its unitary exponential. Let $w$ be measurable and positive almost everywhere, with $m=\operatorname{ess\,inf}_I w>0$ and $M=\operatorname{ess\,sup}_I w<\infty$. The evolution

$$
 G(t)=M_w e^{-itH_V}M_{1/w}
$$

is a strongly continuous group with $G(0)=I_H$, yet its norms obey

$$
 \lim_{t\to0,\ t\ne0}\|G(t)\|_{H\to H}=\frac{M}{m}.
$$

Thus for a nonconstant weight (modulo null sets) the norm jumps at zero. Both signs of time have the same limit. Moreover the least condition number $\|S\|\,\|S^{-1}\|$ over all bounded invertible operators $S$ on $H$ such that $S^{-1}G(t)S$ is unitary for every $t$ is exactly $M/m$, attained by $S=M_w$. The competitors need not be multiplication operators. No derivative of $w$ or regularity of its level sets is assumed.

## Depends on

- [Multiplication operator on $L^2$](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md)
- [Essential range](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/essential-range.md)
- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/boundary-value-problems-and-sturm-theory/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md)
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [The unitary exponential of a self-adjoint operator](../../operator-theory/spectral-theory/partial-hilbert-operators/unitary-evolution-and-product-formulas/unitary-exponential-and-its-domain.md)

## Proof depends on

- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)
- [Parseval's identity on the circle](../fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md)
- [Fourier series of a square-integrable function converge in L²](../fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md)
- [Lebesgue differentiation theorem for doubling measures](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md)
- [Norm of an L² multiplication operator with measurable multiplier](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md)

## Expansion

A good expansion links:

- self-adjointness of a self-adjoint operator plus a bounded self-adjoint operator on the same domain, here $H_V=H_0+M_V$ (no page yet);
- the perturbation bound $\|e^{-itH_V}-e^{-itH_0}\|\le|t|\,\|V\|_\infty$ for a bounded real potential (no page yet);
- the free Dirichlet evolution on $(0,L)$ as the restriction of the free periodic evolution of the odd extension to the circle of length $2L$ (no page yet);
- the transport of a modulated packet by the free periodic evolution: for $k\in(\pi/L)\mathbb Z$, modulation by $e^{ikx}$ commutes with the evolution up to a phase and a translation by $2kt$ (no page yet);
- [Norm of an L² multiplication operator with measurable multiplier](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md);
- [Lebesgue differentiation theorem for doubling measures](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md);
- [Parseval's identity on the circle](../fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md).

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.1, Example 4.2.1, (4.2.3)–(4.2.4), printed p. 132, for the free Dirichlet frequencies and sine modes; §4.5.3, (4.5.10)–(4.5.13), printed pp. 159–160, for the sine series. The main result is derived here.

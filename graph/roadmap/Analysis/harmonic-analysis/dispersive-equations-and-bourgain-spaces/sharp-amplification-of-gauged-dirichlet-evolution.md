# Sharp small-time amplification of weighted Dirichlet Schrödinger evolution

Let $L>0$, $I=(0,L)$ and $H=L^2(I;\mathbb C)$ with Lebesgue measure. Write $H_0$ for the nonnegative Dirichlet Laplacian on $I$. For a bounded real measurable potential $V$, set $H_V=H_0+M_V$ on $D(H_0)$, where $M_a$ denotes multiplication by $a$. Let $w$ be measurable and positive almost everywhere, with $m=\operatorname{ess\,inf}_I w>0$ and $M=\operatorname{ess\,sup}_I w<\infty$. The evolution

$$
 G(t)=M_w e^{-itH_V}M_{1/w}
$$

is a strongly continuous group with $G(0)=I_H$, yet its norms obey

$$
 \lim_{t\to0,\ t\ne0}\|G(t)\|_{H\to H}=\frac{M}{m}.
$$

Thus for a nonconstant weight (modulo null sets) the norm jumps at zero. Both signs of time have the same limit. Moreover the least condition number $\|S\|\,\|S^{-1}\|$ over all bounded invertible operators $S$ on $H$ such that $S^{-1}G(t)S$ is unitary for every $t$ is exactly $M/m$, attained by $S=M_w$. The competitors need not be multiplication operators. No derivative of $w$ or regularity of its level sets is assumed.

## Depends on

- [Multiplication operator on $L^2$](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/lp-mul-clm.md): $M_w$ and $M_{1/w}$ are bounded operators on equivalence classes and inverse to each other. The group is defined by conjugation, not by differentiating its measurable weight.
- [The sine Hilbert basis of $L^2([0, 1])$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-hilbert-basis.md): by rescaling the unit interval and taking real and imaginary parts, $e_j(x)=\sqrt{2/L}\sin(j\pi x/L)$, $j\ge1$, form an orthonormal basis of $H$. The Dirichlet realization is the real diagonal operator with $H_0e_j=(j\pi/L)^2e_j$ and domain $\{f:\sum_{j\ge1}(j\pi/L)^4|\langle e_j,f\rangle|^2<\infty\}$. Its self-adjointness follows by testing the adjoint on each basis vector and using square summability.
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): $M_V$ is bounded and self-adjoint since $V$ is bounded and real. In the adjoint-domain test for $H_V$, subtract the bounded functional contributed by $M_V$: this gives precisely the adjoint-domain test for $H_0$. Hence $H_V$ is self-adjoint on the same domain.

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): let $U_V(t)=e^{-itH_V}$ and $U_0(t)=e^{-itH_0}$. Spectral calculus gives unitary groups: the multipliers have modulus one, multiply according to the group law and converge pointwise to one as $t\to0$.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): dominated convergence in each vector’s finite spectral measure gives strong continuity of the unitary groups, hence also of $G$. On the operator domain the difference quotients for $U_V$ converge to $-iH_V U_V(t)$: use $|e^{-is\lambda}-1|\le |s\lambda|$ and the square integrability of $\lambda$ for the vector.
- [Fatou's lemma](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/fatou-s-lemma/fatou-lemma.md): conversely a norm derivative at zero implies membership in the domain: the squared difference multipliers converge pointwise to $\lambda^2$, and Fatou bounds its spectral integral by the finite liminf of the squared difference-quotient norms. Thus the domain of the generator of $G$ is exactly $M_wD(H_0)$; on this domain it acts by $-iM_wH_VM_{1/w}$.

For $f\in D(H_0)$ differentiate $U_V(t-r)U_0(r)f$ in $r$. The common domain is invariant under $U_0(r)$ and the two derivative terms give $iU_V(t-r)M_V U_0(r)f$. In the product rule, the difference quotient acting on the fixed domain vector $U_0(r)f$ converges as above; the other factor is unitary and strongly continuous. The resulting derivative is norm continuous. Integrating between $0$ and $t$, with oriented integral also for $t<0$, and then using density gives $\|U_V(t)-U_0(t)\|\le |t|\,\|V\|_\infty$. In particular the potential changes the conjugated group by at most $\|M_w\|\|M_{1/w}\|\,|t|\,\|V\|_\infty$. It suffices to prove the lower limit for the free dynamics.
- [Parseval's identity on the circle](../fourier-series/convergence-of-fourier-series/parseval-identity-on-the-circle.md): on the circle of length $2L$ let $U_c(t)$ multiply the Fourier mode $e^{ikx}$ by $e^{-itk^2}$ for $k\in (\pi/L)\mathbb Z$. It is unitary and strongly continuous by Parseval. Odd extension of $f$ across zero and $2L$-periodization sends each sine mode to the same sine on the doubled circle. Restricting its circle evolution back to $I$ therefore gives $U_0(t)f$, first on finite sums and then by density since extension multiplies the ordinary $L^2$ norm by $\sqrt2$. The identity is on equivalence classes; the packet input need not have boundary traces.
- [Fourier series of a square-integrable function converge in L²](../fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): for every circle $L^2$ envelope $b$ and every lattice frequency $k$ the identity

$$
 U_c(t)(e^{ikx}b(x))=e^{ikx-itk^2}(U_c(t)b)(x-2kt)
$$

follows by expanding $(k+j)^2$ for a single mode $j$, then by linearity and norm density since modulation, propagation and translation are isometries. Translations are strongly continuous in their displacement: check on finite sums and approximate in $L^2$ using isometry.

Fix interior points $y,z$ and let $d=z-y$. For $h>0$ small enough, the intervals of radius $h$ about both points lie in $I$. On the doubled circle let $b$ be the indicator of $(y-h,y+h)$, zero elsewhere in $(-L,L)$, and set $b^-(x)=b(-x)$. For each $t\ne0$ choose $k_t\in (\pi/L)\mathbb Z$ nearest to $d/(2t)$, so $|2k_t t-d|\le \pi |t|/L$. Start with $f_t(x)=e^{ik_t x}b(x)$ on $I$. Its odd extension is $e^{ik_t x}b(x)-e^{-ik_t x}b^-(x)$. Applying the identity to both terms, the first evolved envelope differs in $L^2$ by $o(1)$ from $b(x-d)$, the second from $b^-(x+d)$, as $t\to0$ with $h,y,z$ fixed. Indeed the error is at most the norm change of the envelope under $U_c(t)$ plus its norm change under a translation tending to zero. The modulation factors have magnitude one regardless of $k_t$. The first limiting envelope is supported about $z$ and the second about $-z$ in $(-L,L)$; the latter is zero on $I$. Thus on $I$, $U_0(t) f_t$ differs by $o(1)$ in norm from $e^{ik_t x-itk_t^2}b(x-d)$. This uses the reflected term explicitly and holds along every approach through nonzero times.
- [Lebesgue differentiation theorem for doubling measures](../../../MeasureTheory/differentiation-of-measures/differentiation-of-measures/lebesgue-differentiation-theorem/ae-tendsto-average.md): test the conjugated free operator on $M_w f_t$. Its input norm squared is $\int_{y-h}^{y+h}w^2$ independently of $t$; multiplying the packet approximation by bounded $w$ shows that the output norm squared tends to $\int_{z-h}^{z+h}w^2$. Hence the squared lower limit of the operator norm is at least the ratio of these integrals. Now choose $y,z$ to be Lebesgue points of $w^2$ with $w(y)$ as close as desired to $m$ and $w(z)$ as close as desired to $M$. Such choices exist since the essential near-extreme sets have positive measure and almost all interior points are Lebesgue points. Let $h\downarrow0$ at this fixed pair, dividing both integrals by $2h$. Their ratio tends to $w(z)^2/w(y)^2$ with nonzero denominator. Taking the essential extremes and using the bounded-potential estimate proves $\liminf_{t\to0,\ t\ne0}\|G(t)\|\ge M/m$.
- [Norm of an L² multiplication operator with measurable multiplier](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm-of-measurable.md): unitarity of $U_V(t)$ gives $\|G(t)\|\le\|M_w\|\|M_{1/w}\|=M/m$ for all $t$, so the lower limit proves the two-sided limit. For any unitarizing $S$, factor $G(t)=S(S^{-1}G(t)S)S^{-1}$; this gives $\|G(t)\|\le\|S\|\|S^{-1}\|$. Taking the limit shows that no such $S$ can have smaller condition number. Conversely $M_{1/w}G(t)M_w=U_V(t)$ is unitary, proving attainment.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=223), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2.1, Example 4.2.1, (4.2.3)–(4.2.4), printed p. 132, for the free Dirichlet frequencies and sine modes; §4.5.3, (4.5.10)–(4.5.13), printed pp. 159–160, for odd extension and the sine series; §6.2.1, (6.2.1)–(6.2.9), printed pp. 213–214, for the free interval evolution and mode time factors. The bounded-potential estimate, small-time packet bound for measurable weights, norm limit and optimal similarity cost are deductions here.

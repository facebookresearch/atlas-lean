# Pointwise spectral integral for the resolvent kernel

Let $A$ be a real separated self-adjoint realization of $-u''+qu$ in $L^2((a,b),dx)$, with $q$ real and locally integrable. The left endpoint $a$ is finite and regular, so $q$ is integrable up to $a$. Solutions and their first derivatives are locally absolutely continuous. For an angle $0\le\alpha<\pi$, use the left boundary condition $\cos\alpha\,u(a)-\sin\alpha\,u'(a)=0$. Denote by $s(\lambda,\cdot)$ the solution with left data $(s(a),s'(a))=(\sin\alpha,\cos\alpha)$ at energy $\lambda$, and by $\mu$ its scalar spectral measure: the unitary spectral transform uses $s(\lambda,x)$ as its real-energy kernel. The right endpoint carries the separated boundary condition of $A$ if one is required. For $z\in\rho(A)$ let $G(z,x,y)$ be the continuous Green kernel of $(A-zI)^{-1}$ in the spatial variables. For all $x,y\in(a,b)$,

$$G(z,x,y)=\int_{\mathbb R}\frac{s(\lambda,x)s(\lambda,y)}{\lambda-z}\,d\mu(\lambda),$$

and the integral is absolutely convergent. At a real resolvent point a value at $\lambda=z$ is immaterial, since that point lies outside the closed support of $\mu$. The formula is pointwise, including $x=y$, rather than just an identity of $L^2$ rows.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Weighted spectral integrability of the left solution](weighted-spectral-integrability-of-the-left-solution.md): take $\gamma=1$ for absolute integrability. On the closed spectral support, $(1+|\lambda|)/|\lambda-z|$ is bounded, even when $z$ is real and in a spectral gap.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): apply Cauchy–Schwarz to the two real solutions divided by $(1+|\lambda|)^{1/2}$ in $L^2(d\mu)$.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): on a bounded energy band the regular-left solution depends continuously on position and energy, and the measure is locally finite. For the remaining tail, use the local uniform moment control with $1/2<\gamma<1$: outside $|\lambda|\le R$ the extra power from the denominator tends uniformly to zero. This supplies continuity of the integral, without treating a pointwise bound on each separate moment as a common majorant.
- [Spectral integration against a projection-valued measure](../../spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): in the scalar spectral representation the resolvent multiplier is the reciprocal of energy minus the resolvent parameter. The inverse transform initially gives equality as a spatial equivalence class; continuity of both sides then fixes it at every interior point.
- [Scalar spectral transform of a Green kernel row](scalar-spectral-transform-of-a-green-kernel-row.md)

## Expansion


The Green-row transform and its inverse identify the limit of the spectral cutoffs in $L^2$ for each fixed interior $x$. The remaining step is to record the locally uniform form of the weighted estimate (9.84) used in the proof of Lemma 9.22, p. 241, and use it to justify uniform tail control on compact spatial intervals. This gives the continuity needed to upgrade the $L^2$ identity to a pointwise identity.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=253), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.4, Lemma 9.22 and (9.85), p. 241, following (9.84); Green kernel and its row transform in §9.3, Lemma 9.15, (9.57)–(9.58), p. 236, and inverse transform (9.47), p. 234.

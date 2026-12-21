# The singular part determines the variation error in two-sided Stieltjes inversion

Let $\mu=f\,dx+\mu_s$ be a complex Borel measure of finite total variation on $\mathbb R$, with $f\in L^1$ and $\mu_s$ singular to Lebesgue measure. Define its Borel transform $F(z)=\int(t-z)^{-1}\,d\mu(t)$ off the real line. For $y>0$ take the normalized jump

$$
J_y(x)=\frac{F(x+iy)-F(x-iy)}{2\pi i}.
$$

Then

$$
\lim_{y\downarrow0}\|J_y\|_1=\|\mu\|_{\rm TV},\qquad
\lim_{y\downarrow0}\|J_y\,dx-\mu\|_{\rm TV}=2\|\mu_s\|_{\rm TV}.
$$

Thus the jump recovers the total variation even when the regularized measures do not converge in variation norm. They converge in that norm precisely when $\mu$ is absolutely continuous. The full variation norm is used, not half of it; neither the upper imaginary part alone nor the signed mass of the singular part gives this formula for general complex measures.

## Depends on

- [Integral pairing of a bounded measurable function and complex measure](../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md): each half-plane value pairs the same complex measure with a bounded kernel. Reflection across the real axis need not conjugate the value of the transform.
- [Total variation norm of a scalar measure](../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/variation-norm.md): $\|\nu\|_{\rm TV}=|\nu|(\mathbb R)$ for a complex measure. Equivalently this is the supremum of $\sum_j|\nu(E_j)|$ over finite Borel partitions.
- [Lebesgue decomposition theorem](../../../MeasureTheory/absolute-continuity-densities/lebesgue-decomposition-of-measures/have-lebesgue-decomposition-of-sigma-finite.md): apply the positive-measure decomposition to the positive and negative parts of the real and imaginary measures. The combined singular part is carried by a Lebesgue-null Borel set.

## Proof depends on

- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md): subtracting the kernels gives $J_y=P_y*\mu$, where $P_y(t)=y/[\pi(t^2+y^2)]$ has integral one. The variation bound and integration first in $x$ give $\|P_y*\nu\|_1\le\|\nu\|_{\rm TV}$ for every finite complex $\nu$. For any continuous compactly supported test $h$, Fubini gives $\int h(P_y*\nu)\,dx=\int(P_y*h)\,d\nu$. The latter tends to $\int h\,d\nu$: uniform continuity handles $|t|\le\delta$ and the integral of $P_y$ outside this interval tends to zero by the substitution $t=ys$.
- [Smooth compactly supported functions are dense in $L^p$](../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): the supremum of $|\int h\,d\nu|$ over continuous compactly supported $h$ with $|h|\le1$ is $\|\nu\|_{\rm TV}$. Indeed, on each cell of a finite partition take a constant phase making its mass nonnegative real (use zero for zero mass). Approximate this bounded simple function in $L^1(|\nu|)$ by smooth compactly supported complex functions and project their values onto the closed unit disk. This preserves compact support, continuity and convergence. Taking the supremum over partitions proves the claim. Testing the preceding weak limit on these $h$ gives $\liminf\|P_y*\nu\|_1\ge\|\nu\|_{\rm TV}$, matching the upper bound. Also $\|P_y*f-f\|_1\to0$: integrate the $L^1$ errors of translations of $f$ against $P_y$. These errors are at most $2\|f\|_1$ and tend to zero at the origin, first for smooth compactly supported functions and then for all $L^1$ functions by density.
- [Total variation of a measure given by an integrable density](../../../MeasureTheory/signed-vector-measures/total-variation-of-scalar-measures/density-variation.md): the singular measure $-\mu_s$ and the measure $(J_y-f)\,dx$ are carried on disjoint sets, so their variation masses add. Thus the error is exactly $\|\mu_s\|_{\rm TV}+\|J_y-f\|_1$. Since $J_y-f=P_y*\mu_s+(P_y*f-f)$, the second summand differs from $\|P_y*\mu_s\|_1$ by at most $\|P_y*f-f\|_1$. Applying the first limit to $\mu_s$ yields the factor two, without any positivity assumption on its phases.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4, Problem 3.29, printed p. 128. Two-sided inversion on intervals for complex measures is posed as an exercise in this problem. Compare the positive-measure Poisson-kernel computation in Theorem 3.23, (3.104) and its proof, pp. 123–124. The full variation limits, in particular the exact error when singular mass is present, are deductions here.

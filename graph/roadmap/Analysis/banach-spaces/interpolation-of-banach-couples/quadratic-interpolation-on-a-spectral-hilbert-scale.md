# Quadratic interpolation on a spectral Hilbert scale

Let $B$ be a possibly unbounded self-adjoint operator on a complex Hilbert space $H$ with spectrum contained in $[1,\infty)$. Give $D(B)$ the norm $\|v\|_1=\|Bv\|$. For $x\in H$, write $\mu_x(E)=\langle x,P_B(E)x\rangle$ for its scalar spectral measure and define the quadratic decomposition cost by

$$
 K_2(t,x)^2=\inf_{v\in D(B)}\left(\|x-v\|^2+t^2\|Bv\|^2\right),\qquad t>0.
$$

The unique minimizer is $v_t=(I+t^2B^2)^{-1}x$, and the minimum is

$$
 K_2(t,x)^2=\int_{[1,\infty)}\frac{t^2\lambda^2}{1+t^2\lambda^2}\,d\mu_x(\lambda).
$$

For $0<\theta<1$ the following identity holds in $[0,\infty]$:

$$
 \int_0^\infty t^{-2\theta} K_2(t,x)^2\,\frac{dt}{t}
 =\frac{\pi}{2\sin(\pi\theta)}\int_{[1,\infty)}\lambda^{2\theta}\,d\mu_x(\lambda).
$$

Thus the quadratic real interpolation norm of $x$, the square root of the left side of this identity, is finite exactly on $D(B^\theta)$, where it is $\sqrt{\pi/(2\sin(\pi\theta))}\,\|B^\theta x\|$. This exact factor is for the quadratic cost $K_2$; nothing is claimed here for the cost $\inf_{v\in D(B)}(\|x-v\|+t\|Bv\|)$ built from the sum of the two norms. Moreover, knowing $K_2(t_j,x)$ at **any** sequence of positive scales $t_j\to\infty$ determines $\mu_x$ uniquely, including its total mass. This is a statement of exact determination of the measure, not of the vector or of stable numerical recovery.

## Depends on

- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../operator-theory/symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md)
- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): $P_B$ is the projection-valued measure representing $B$, and $(I+t^2B^2)^{-1}$ and $B^\theta$ are defined by the Borel calculus of $B$.
- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): $D(B^\theta)$ is the maximal domain of the function $\lambda\mapsto\lambda^\theta$ integrated against $P_B$.

## Proof depends on

- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)
- [Residue theorem for a simple closed curve](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)
- [Hausdorff moment determinacy on [0, 1]](../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md)

## Expansion

A good expansion links:

- a page defining the real interpolation $K$-method for a compatible couple of Banach spaces, with the quadratic cost $K_2$ as a variant (no such page yet);
- the unique minimizer of the quadratic decomposition cost: for $t>0$ the infimum defining $K_2(t,x)^2$ is attained exactly at $(I+t^2B^2)^{-1}x$ (no page yet);
- the scalar integral $\int_0^\infty u^{1-2\theta}(1+u^2)^{-1}\,du=\pi/(2\sin(\pi\theta))$ for $0<\theta<1$ (Teschl, Problem 3.36, printed p. 129, with exponent $2\theta$);
- the recovery of the inverse moments of a finite measure on $[1,\infty)$ from the values $\int t_j^2\lambda^2/(1+t_j^2\lambda^2)\,d\mu$ along a sequence $t_j\to\infty$ (no page yet);
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md);
- [Residue theorem for a simple closed curve](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md);
- [Hausdorff moment determinacy on [0, 1]](../../harmonic-analysis/integral-transforms/moment-problem-for-compactly-supported-measures/measure-eq-of-forall-integral-pow-eq.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=116), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, Theorem 3.2, (3.29)–(3.30), printed p. 104, for the domains and squared norms of spectral multipliers, which define $D(B^\theta)$ and $\|B^\theta x\|$. The main result is derived here.

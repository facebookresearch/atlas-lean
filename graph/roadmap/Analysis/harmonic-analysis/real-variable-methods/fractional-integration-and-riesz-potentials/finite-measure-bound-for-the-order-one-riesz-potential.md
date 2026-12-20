# Finite-measure bound for the order-one Riesz potential

Let $n\ge2$, $1\le p<\infty$, and let $\Omega\subseteq\mathbb R^n$ be measurable with $|\Omega|<\infty$. For $f\in L^p(\Omega)$, extend $|f|$ by zero outside $\Omega$. Its order-one Riesz potential satisfies

$$
\|I_1(|f|\mathbf1_\Omega)\|_{L^p(\Omega)}\le C(n,p)|\Omega|^{1/n}\,\|f\|_{L^p(\Omega)}.
$$

Both norms are on $\Omega$; in particular the target exponent is the same as the input exponent.

## Depends on

- [Euclidean Riesz potential](euclidean-riesz-potential.md): use the unnormalized Euclidean scalar kernel.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): Lebesgue measure gives the indicated norms.
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md): only the measure of the integration set enters the scale factor.

## Proof depends on

- [Order-one Riesz kernel on finite-measure sets](order-one-riesz-kernel-on-finite-measure-sets.md): the integrals of the kernel in either variable over the finite-measure set have the same uniform bound.
- [Hölder's inequality for functions with values in $[0, \infty]$](../../../../MeasureTheory/lp-spaces/h-lder-and-minkowski-inequalities-for-integrals/h-lder-s-inequality/lintegral-mul-le-lp-mul-lq.md): for $p>1$ apply Hölder in the kernel-weighted measure: the $p$th power of the potential is bounded by the kernel mass to the power $p-1$ times the integral of $|f|^p$ against the kernel.
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md): integrate in the other variable and interchange the nonnegative integrals. For $p=1$, this interchange and the kernel-mass bound suffice on their own.

## Sources

- Juha Kinnunen, [*Sobolev Spaces*, §5.2, “Representation formulas and Riesz potentials”](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=131), Department of Mathematics, Aalto University, 2026, Lemma 5.15 and proof, printed p. 128.

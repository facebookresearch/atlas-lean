# A nonzero complex measure with zero upper-half-plane Borel transform

Give the real line the complex Borel measure $d\mu(t)=(t-i)^{-2}\,dt$ and set $B_\mu(z)=\int_{\mathbb R}(t-z)^{-1}\,d\mu(t)$ for $z\notin\mathbb R$. Then $\mu$ has finite total variation, and

$$B_\mu(z)=\begin{cases}0,&\operatorname{Im} z>0,\\[2pt]-2\pi i/(z-i)^2,&\operatorname{Im} z<0.\end{cases}$$

Here the same measure is used in both half-planes.

## Depends on

- [Integral pairing of a bounded measurable function and complex measure](../../../../../MeasureTheory/signed-vector-measures/bounded-measurable-integration-against-complex-m/complex-integral.md)

## Proof depends on

- [Residue theorem for a simple closed curve](two-pi-i-inv-mul-curve-integral-eq-finsu-2.md)
- [ML estimate for contour integrals](../../contour-integrals-and-antiderivatives/norm-contour-integral-le.md)

## Expansion

A good expansion links:

- a page for complex measures with an integrable density $g$ with respect to Lebesgue measure: the total variation is $\int|g|\,dt$, and $\int f\,d\mu=\int fg\,dt$ for bounded Borel $f$;
- a page for the limit $\lim_{R\to\infty}\int_{-R}^R(t-w)^{-1}\,dt=i\pi\operatorname{sgn}(\operatorname{Im}w)$ for non-real $w$;
- a page for the partial-fraction decomposition of $(t-i)^{-2}(t-z)^{-1}$ for $z\ne i$;
- the [Dominated convergence theorem](../../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/README.md).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=140), AMS Graduate Studies in Mathematics 157 (2014), §3.4, printed p. 128: Problem 3.29 for the Borel transform $\int(t-z)^{-1}\,d\mu(t)$ of a complex measure, on both half-planes, and Problem 3.30 for the density $(t-i)^{-2}$. The main result is derived here.

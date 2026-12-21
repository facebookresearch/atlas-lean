# The real-axis jump and principal value of the Cauchy density

Let $a\in\mathbb R$ and $h>0$. Put $w_h(t)=h/[\pi((t-a)^2+h^2)]$. The Stieltjes transform $F(z)=\int_{\mathbb R}w_h(t)/(t-z)\,dt$ of this probability density has different rational expressions in the two half-planes:

$$
F(z)=\begin{cases}(a-ih-z)^{-1},&\operatorname{Im}z>0,\\(a+ih-z)^{-1},&\operatorname{Im}z<0.\end{cases}
$$

Consequently at every $x\in\mathbb R$ the upper boundary value minus the lower one is $2\pi i w_h(x)$, and their average is

$$
\operatorname{pv}\!\int_{\mathbb R}\frac{w_h(t)}{t-x}\,dt=\frac{a-x}{(a-x)^2+h^2}.
$$

Here the principal value removes a symmetric interval about $x$. At positive height $\eta$, the smoothed density is exactly $\pi^{-1}\operatorname{Im} F(x+i\eta)=w_{h+\eta}(x)$. The rational continuation of the upper expression across the real axis is therefore **not** the lower-half-plane transform of the same measure.

## Depends on

- [Stieltjes transform of a probability measure](../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md): use the convention with denominator $t-z$. The lower value is defined by integrating the same real measure, hence is the conjugate of the upper value at the reflected argument.

## Proof depends on

- [Change of variables in the Lebesgue integral on the line](../../real-functions/integration/change-of-variables-on-an-interval.md): the substitution $t=a+h\tan\theta$ sends $w_h(t)\,dt$ to $d\theta/\pi$ on $(-\pi/2,\pi/2)$, giving mass one. The transform is absolutely convergent off the line since $|t-z|\ge|\operatorname{Im}z|$.
- [Residue theorem for a simple closed curve](../../complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/residue-theorem/two-pi-i-inv-mul-curve-integral-eq-finsu-2.md): for $z$ above the line, integrate $w_h(\zeta)/(\zeta-z)$ from left to right and close in the lower half-plane. The large arc contributes $O(R^{-2})$ and the only enclosed pole is $a-ih$, of residue $-1/[2\pi i(a-ih-z)]$. The clockwise orientation gives the first branch; reflection gives the second. Substituting $z=x+i\eta$ and taking its imaginary part gives the broadened density. Taking limits from both sides then gives the stated jump and average.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): the real part of the upper integral pairs $w_h(x+s)$ with $s/(s^2+\eta^2)$. On $|s|<1$ subtract $w_h(x)$: its constant contribution is zero for each $\eta$ by oddness, and the remaining product is bounded uniformly in $\eta$ because the density is locally Lipschitz. On $|s|\ge1$ the product is bounded by $w_h(x+s)/|s|$. Dominated convergence now gives the principal value, since the subtracted constant also integrates to zero on symmetric punctured intervals. This identifies the average as a real integral limit, not just a formal combination of boundary values.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=132), AMS Graduate Studies in Mathematics 157 (2014), §3.4, opening example on printed p. 120, for the upper-half-plane reciprocal with a nonreal pole and the reflection convention. Theorems 3.22–3.23, (3.103)–(3.105), p. 123, identify finite representing measures and their inversion. The normalized density, two-branch evaluation, width addition and principal-value formula above are deductions for the pole $a-ih$.

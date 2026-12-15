# The decoupled $L^p$ norm for paraboloid frequency caps

Let $n\ge 2$, $\delta>0$, and $2\le p\le\infty$. Use the [frequency-cap family $\mathcal P_\delta$](paraboloid-frequency-caps.md). For a function $f$ on $\mathbb R^n$, write $\widehat f$ for its Fourier transform and $f_\theta$ for its Fourier restriction to $\theta$, so that

$$
\widehat{f_\theta}=\mathbf 1_\theta\widehat f.
$$

For functions with Fourier support in $\mathcal A_\delta$ and with $f_\theta\in L^p(\mathbb R^n)$ for every $\theta\in\mathcal P_\delta$, define

$$
\|f\|_{p,\delta}
=
\left(\sum_{\theta\in\mathcal P_\delta}
\|f_\theta\|_{L^p(\mathbb R^n)}^2\right)^{1/2}.
$$

Here $\mathbf 1_\theta$ is the indicator of $\theta$, and $L^p$ is the [$L^p$ norm](../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md) for Lebesgue measure; $L^\infty$ uses the [essential supremum](../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md).

## Depends on

- [Frequency caps for the truncated paraboloid](paraboloid-frequency-caps.md)

## Expansion

- Define the Fourier transform $\widehat f$ of the functions on $\mathbb R^n$ considered here (Bourgain–Demeter, Section 1).

## Sources

- J. Bourgain and C. Demeter, *The proof of the $\ell^2$ decoupling conjecture*, Annals of Mathematics **182** (2015), 351–389, Section 3, the definition of $\|f\|_{p,\delta}$ at the start of the section, [DOI: 10.4007/annals.2015.182.1.9](https://doi.org/10.4007/annals.2015.182.1.9).

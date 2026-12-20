# Monotone rearrangement improves quantile and probability curves

Sorting an estimate of a monotone curve, such as a quantile regression curve, produces a monotone estimate that is never farther from the truth in any Lebesgue norm, and the sorting map is Hadamard differentiable so limit theory transfers.

**Setting.** Let $\mathcal{T}=[a,b]$ with normalized Lebesgue measure, $f_0:\mathcal{T}\to\mathbb{R}$ weakly increasing and $\hat f:\mathcal{T}\to\mathbb{R}$ bounded measurable. The increasing rearrangement of $\hat f$ is

$$
\hat f^*(a)=\operatorname{ess\,inf}\hat f,\qquad \hat f^*(t)=\inf\{y:F(y)\ge(t-a)/(b-a)\}\quad(a<t\le b),\qquad F(y)=\frac{1}{b-a}\int_a^b\mathbf{1}\{\hat f(u)\le y\}\,du.
$$

**Theorem (Chernozhukov, Fernandez-Val and Galichon 2010).** (i) $\hat f^*$ is weakly increasing and for every $p\in[1,\infty]$,

$$
\lVert\hat f^*-f_0\rVert_p\le\lVert\hat f-f_0\rVert_p.
$$

(ii) If $f_0$ is continuously differentiable with $f_0'>0$ on $\mathcal{T}$, the map $f\mapsto f^*$ is Hadamard differentiable at $f_0$ tangentially to continuous functions, with derivative $h\mapsto h$. Hence if $a_n(\hat f-f_0)\rightsquigarrow G$ in $\ell^\infty(\mathcal{T})$ with $G$ continuous, then $a_n(\hat f^*-f_0)\rightsquigarrow G$, and bootstrap validity transfers. Applied to $\tau\mapsto x^\top\hat\beta(\tau)$ on $[\epsilon,1-\epsilon]$ it removes quantile crossing.

## Depends on

- [Linear quantile regression estimator](linear-quantile-regression-estimator.md)

## Proof depends on

None.

## Expansion

- Reduce (i) to step functions and use that rearrangement is a contraction via the rearrangement inequality for convex losses.
- Pass to general bounded functions by approximation.
- For (ii), show perturbations of a strictly increasing differentiable function by small continuous directions are rearranged to first order as the identity, uniformly over compact sets of directions, and apply the functional delta method.

## Sources

- V. Chernozhukov, I. Fernandez-Val and A. Galichon (2010), [Quantile and Probability Curves Without Crossing](https://doi.org/10.3982/ecta7880), Econometrica 78(3), 1093-1125.

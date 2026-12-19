# Subinterval rescaling for moment-curve decoupling

Let $n\ge2$ be an integer, $2\le p<\infty$, $0<\delta\le1$, and $0<\rho\le1$. Let $I\subseteq[0,1]$ be an interval of length $\delta^\rho$, let $B\subset\mathbb R^n$ be a ball of radius $\delta^{-n}$, and let $g\in L^1([0,1])$ be complex valued. Here $E^{(n)}$ is the [extension operator](moment-curve-extension-operator.md), $L^p(w_B)$ its [weighted norm](moment-curve-extension-operator.md), and $V_{p,n}$ the [decoupling constant](moment-curve-extension-decoupling-constant.md). At scales for which the equal-length interval sums and $V_{p,n}(\delta^{1-\rho})$ are defined, one has

$$
\|E_I^{(n)}g\|_{L^p(w_B)}
\lesssim
V_{p,n}(\delta^{1-\rho})
\left(\sum_{\substack{J\subset I\\|J|=\delta}}
\|E_J^{(n)}g\|_{L^p(w_B)}^2\right)^{1/2}.
$$

The sum is over the partition of $I$ into intervals of length $\delta$; assume $|I|/\delta=\delta^{\rho-1}$ is an integer. The symbol $\lesssim$ denotes an inequality up to a constant independent of the scale, ball and function, depending only on the dimension and the Lebesgue index.

## Depends on

- [Extension operator for the moment curve](moment-curve-extension-operator.md)
- [Moment-curve extension decoupling constant](moment-curve-extension-decoupling-constant.md)
- [The $\ell^2$ decoupling constant for a frequency neighborhood](l2-decoupling-constant.md)

## Proof depends on

- [Summing weighted decoupling square sums](weighted-decoupling-square-sum-summation.md)

## Expansion


The [weighted square-sum inequality](weighted-decoupling-square-sum-summation.md) combines local estimates once they have been obtained on balls at the rescaled radius. To finish the proof of Lemma 7.3, carry out the degree-$n$ translation and anisotropic dilation and justify the comparison of the transformed weight with ball weights at radius $(\delta^{1-\rho})^{-n}$. Bourgain–Demeter–Guth refer to Section 7 of Bourgain and Demeter's paper on decouplings for curves and hypersurfaces with nonzero Gaussian curvature for the rescaling argument.

## Sources

- J. Bourgain, C. Demeter, and L. Guth, *Proof of the main conjecture in Vinogradov's Mean Value Theorem for degrees higher than three*, Ann. of Math. 184(2) (2016), 633–682, Section 2 and Section 7, Lemma 7.3, [DOI: 10.4007/annals.2016.184.2.7](https://doi.org/10.4007/annals.2016.184.2.7).

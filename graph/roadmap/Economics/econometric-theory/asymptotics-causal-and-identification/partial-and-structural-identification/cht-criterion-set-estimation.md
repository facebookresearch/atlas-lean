# Chernozhukov-Hong-Tamer criterion-function set estimation

Chernozhukov, Hong and Tamer showed that when the identified set is the zero set of a population criterion, a level set of the sample criterion with a slowly growing cutoff estimates it consistently in Hausdorff distance at an explicit rate, and subsampling yields confidence regions for the set.

**Setting.** $\Theta\subset\mathbb{R}^k$ compact; a continuous criterion $Q:\Theta\to[0,\infty)$ with nonempty identified set $\Theta_I=\{\theta:Q(\theta)=0\}$; sample criteria $Q_n\ge 0$ and a normalizing sequence $a_n\to\infty$. Assume (a) $\sup_\Theta|Q_n-Q|\to 0$ in probability; (b) $\sup_{\theta\in\Theta_I}a_nQ_n(\theta)=O_p(1)$; (c) a polynomial minorant: for some $\delta,C,\gamma>0$, with probability tending to one, $Q_n(\theta)\ge C\min\{\delta,d(\theta,\Theta_I)\}^\gamma$ for all $\theta$ with $d(\theta,\Theta_I)\ge(\varepsilon_n/a_n)^{1/\gamma}$, for any $\varepsilon_n\to\infty$.

**Theorem (Chernozhukov, Hong and Tamer 2007).** Let $\hat\Theta_I=\{\theta\in\Theta:a_nQ_n(\theta)\le c_n\}$ with $c_n\to\infty$ and $c_n/a_n\to 0$. Then

$$
d_H(\hat\Theta_I,\Theta_I)=O_p\big((c_n/a_n)^{1/\gamma}\big).
$$

If $\sup_{\theta\in\Theta_I}a_nQ_n(\theta)$ converges in distribution to a law continuous and strictly increasing at its $1-\alpha$ quantile, assume additionally the subsampling conditions of Chernozhukov, Hong and Tamer (2007) guaranteeing consistency of the empirical subsampling distribution of the supremum on $\Theta_I$ and asymptotically negligible error from replacing $\Theta_I$ by $\hat\Theta_I$ in the subsamples; then the region $\{\theta:a_nQ_n(\theta)\le\hat c\}$, with $\hat c$ the $1-\alpha$ quantile of the subsampled statistic $\sup_{\theta\in\hat\Theta_I}a_bQ_b(\theta)$ ($b\to\infty$, $b/n\to 0$), contains $\Theta_I$ with probability tending to $1-\alpha$.

## Expansion

- Use (b) and $c_n\to\infty$ to show $\Theta_I\subseteq\hat\Theta_I$ with probability tending to one.
- Use the minorant (c) to bound how far points of $\hat\Theta_I$ lie from $\Theta_I$, giving the Hausdorff rate.
- Show subsampling consistently estimates the quantiles of the supremum statistic over the set, using the set estimator in place of $\Theta_I$.

## Depends on

- [Identified set and sharpness](identified-set-and-sharp-bounds.md)
- [Extremum estimator](../extremum-gmm-and-empirical-likelihood/extremum-estimator.md)

## Proof depends on

- [Extremum estimator consistency](../extremum-gmm-and-empirical-likelihood/extremum-estimator-consistency.md)

## Sources

- [V. Chernozhukov, H. Hong and E. Tamer, Estimation and Confidence Regions for Parameter Sets in Econometric Models, Econometrica 75 (2007), 1243-1284](https://doi.org/10.1111/j.1468-0262.2007.00794.x)

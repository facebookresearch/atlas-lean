# Asymptotic normality of honest random forests

Random forests of honest, regular, subsampled trees, averaged over all subsamples, give pointwise predictions that are asymptotically Gaussian and centered at the regression function, with a consistent infinitesimal jackknife variance.

**Theorem (Wager–Athey).** Let $(X_i,Y_i)$ be i.i.d. with $X_i\in[0,1]^d$ having a density bounded away from $0$ and $\infty$, $\mu(x)=\mathbb E[Y\mid X=x]$ and $\mu_2(x)=\mathbb E[Y^2\mid X=x]$ Lipschitz, $\operatorname{Var}(Y\mid X=x)>0$, and $\mathbb E[|Y-\mu(x)|^{2+\delta}\mid X=x]\le M$ uniformly for some $\delta,M>0$. Fix $\alpha\in(0,0.2]$, a leaf-size parameter $k$ and $\pi\in(0,1]$, and let $T$ be a tree-growing procedure that is honest (the responses used to estimate leaf values are not used to choose splits), $\alpha$-regular (each split leaves at least a fraction $\alpha$ of the parent's training points on each side, and leaves hold between $k$ and $2k-1$ points), symmetric in the training indices, and random-split (each coordinate is split with probability at least $\pi/d$ at every node). Let

$$
\hat\mu_n(x)=\binom{n}{s_n}^{-1}\sum_{|S|=s_n}\mathbb E_\xi\,T(x;\xi,S)
$$

be the forest averaging over all subsamples $S$ of size $s_n\asymp n^{\beta}$ and the tree randomization $\xi$ (in practice approximated by sufficiently many Monte Carlo trees). If

$$
\beta_{\min}:=1-\Big(1+\frac{d}{\pi}\cdot\frac{\log(\alpha^{-1})}{\log((1-\alpha)^{-1})}\Big)^{-1}<\beta<1,
$$

then for every fixed $x$ there are $\sigma_n(x)\to0$ with $(\hat\mu_n(x)-\mu(x))/\sigma_n(x)\Rightarrow N(0,1)$, and the infinitesimal jackknife estimate $\hat V_{IJ}(x)$ satisfies $\hat V_{IJ}(x)/\sigma_n^2(x)\to1$ in probability.

## Expansion

View the complete forest as a U-statistic of order $s_n$ and apply the Hoeffding (Hájek) projection, showing that the projection's variance dominates via an incrementality lemma that uses honesty and regularity; the projection is for the complete subsample average, and a Monte Carlo forest inherits the result when its Monte Carlo error is negligible. Bound the bias by showing leaves shrink in every coordinate at a polynomial rate, using random-split and $\alpha$-regularity; the condition on $\beta$ makes the bias negligible relative to $\sigma_n$. Apply a Lindeberg CLT to the projection, and prove consistency of the infinitesimal jackknife.

## Depends on

None.

## Proof depends on

- [Hájek projection of a U-statistic](../../../../Probability/nonparametric-survival/u-statistics/hajek-projection.md)

## Sources

- S. Wager and S. Athey, *Estimation and inference of heterogeneous treatment effects using random forests*, Journal of the American Statistical Association 113(523) (2018), main theorems on asymptotic normality and variance estimation (Section 3). <https://doi.org/10.1080/01621459.2017.1319839>

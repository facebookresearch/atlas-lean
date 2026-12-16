# Information saturation from differential noise correlations

Adding a rank-one differential noise correlation aligned with the population tuning-curve derivative strictly caps linear Fisher information at the reciprocal correlation strength regardless of population size.

**Theorem.** Let $\mu'(s) \in \mathbb{R}^N$ be the tuning-curve derivative vector at stimulus $s$, let $\Sigma_0 \in \mathrm{Sym}_N^+(\mathbb{R})$ be a symmetric positive definite baseline noise covariance, and let $\varepsilon > 0$. Define the perturbed noise covariance with *differential correlations*

$$
\Sigma = \Sigma_0 + \varepsilon\, \mu'(s)\mu'(s)^\top \succ 0,
$$

and write $I_0 = \mu'(s)^\top \Sigma_0^{-1} \mu'(s) \ge 0$ for the baseline linear Fisher information. Then the linear Fisher information $I_{\mathrm{lin}} = \mu'(s)^\top \Sigma^{-1} \mu'(s)$ satisfies the exact identity

$$
I_{\mathrm{lin}} = \frac{I_0}{1 + \varepsilon I_0} < \frac{1}{\varepsilon}.
$$

In particular, for any sequence of growing populations whose baseline information diverges ($I_0(N) \to \infty$ as $N \to \infty$) while $\varepsilon > 0$ remains fixed, $I_{\mathrm{lin}}(N)$ saturates at the finite ceiling $1/\varepsilon$.

**Derivation.** Because $\Sigma_0 \succ 0$ and $\varepsilon > 0$, $1 + \varepsilon I_0 \ge 1 > 0$ (where $I_0 = \mu'^\top\Sigma_0^{-1}\mu'$). The Sherman–Morrison rank-one inverse formula gives

$$
\Sigma^{-1} = \Sigma_0^{-1} - \frac{\varepsilon\,\Sigma_0^{-1}\mu'(\mu')^\top\Sigma_0^{-1}}{1 + \varepsilon I_0}.
$$

Contracting with $\mu'$ simplifies $I_0 - \varepsilon I_0^2/(1 + \varepsilon I_0)$ directly to $I_0 / (1 + \varepsilon I_0)$. Biologically, $\varepsilon$ corresponds to shared upstream stimulus jitter $\delta s \sim \mathcal{N}(0, \varepsilon)$ that no downstream decoder can average away.

## Depends on

- [Fisher information of a correlated multivariate Gaussian neural population](correlated-gaussian-population-fisher-information.md)

## Proof depends on

- [Fisher information of a correlated multivariate Gaussian neural population](correlated-gaussian-population-fisher-information.md)

## Sources

- R. Moreno-Bote, J. Beck, I. Kanitscheider, X. Pitkow, P. Latham, and A. Pouget, "Information-limiting correlations," *Nature Neuroscience* 17(10) (2014), 1410–1417, Eqs. (2)–(5). <https://doi.org/10.1038/nn.3807>

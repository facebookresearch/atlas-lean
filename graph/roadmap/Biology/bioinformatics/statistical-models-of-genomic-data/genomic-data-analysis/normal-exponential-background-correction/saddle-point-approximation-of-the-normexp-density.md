# Saddle-point approximation of the normal–exponential density

Let $\mu$ be real, $\sigma > 0$ and $\alpha > 0$, and let $B$ and $S$ be independent real random variables on a probability space, $B$ normal with mean $\mu$ and variance $\sigma^2$ and $S$ exponential with mean $\alpha$ (rate $1/\alpha$). Let $X = B + S$ and let $K(\theta) = \log \mathbb{E}\, e^{\theta X}$ be its cumulant generating function. For an observation $x$, write $y = x - \mu$ and

$$\hat\theta = \frac{(\sigma^2 + \alpha y) - \sqrt{(\sigma^2 - \alpha y)^2 + 4 \sigma^2 \alpha^2}}{2 \sigma^2 \alpha} .$$

For a real function $F$, a tilt $t$ and a point $x$, the second-order saddle-point (tilted Edgeworth) formula is

$$T_F(t, x) = \frac{\exp\big(F(t) - t x\big)}{\sqrt{2\pi F''(t)}} \exp\!\left(\frac{\rho_4}{8} - \frac{5 \rho_3^2}{24}\right), \qquad \rho_r = \frac{F^{(r)}(t)}{\big(\sqrt{F''(t)}\big)^{r}} ,$$

where a derivative that does not exist counts as $0$, $\sqrt{s} = 0$ for $s \le 0$, and a quotient by $0$ is $0$. Let $K_0(\theta) = \mu\theta + \tfrac{1}{2}\sigma^2\theta^2 - \log(1 - \alpha\theta)$.

**Theorem.** For every real $x$:

1. **Saddle point.** For every real $\theta$, the conditions $\theta < 1/\alpha$ and $K'(\theta) = x$ hold exactly when $\theta = \hat\theta$. So the saddle-point equation $K'(\theta) = x$ has exactly one solution with $\theta < 1/\alpha$, namely $\hat\theta$.
2. **Approximation.** The saddle-point approximation $\hat f_X(x) = T_K(\hat\theta, x)$ of the density of $X$ at $x$ equals $T_{K_0}(\hat\theta, x)$.

The theorem says nothing about how close $\hat f_X(x)$ is to the density of $X$ at $x$.

## Remarks

The source's claims beyond the statement above. Silver, Ritchie and Smyth use $\hat f_X$ to estimate $\mu$, $\sigma$ and $\alpha$ from observed intensities $x_1, \dots, x_n$.

- **Numerical accuracy** (Sections 1 and 2.2). In floating-point arithmetic the density of $X$ is hard to compute with full relative accuracy, because both of its factors suffer from cancellation. The logarithm of $\hat f_X$ has a closed form with good relative accuracy, and $\hat f_X$ typically stays accurate far into the tails.
- **Choice of the tilt** (Section 2.2). Let $f_X$ be the density of $X$. For $\theta < 1/\alpha$ the function $t \mapsto f_X(t)\, e^{\theta t - K(\theta)}$ is a probability density with mean $K'(\theta)$. For $\theta = \hat\theta$ the mean is $x$, and this choice makes the Edgeworth expansion at $x$ as accurate as possible. For the method the source cites Barndorff-Nielsen and Cox (1981, pp. 104 and 106).
- **Computing $\hat\theta$** (Sections 1 and 2.2; supplementary material, "Locating the saddlepoint"). For some values of $\sigma$ and $\alpha$ the closed form of $\hat\theta$ loses accuracy by cancellation. The authors therefore locate the saddle point by bounded root finding. They state that their iteration converges globally and reaches full floating-point accuracy in all cases.
- **Estimation** (Sections 2.3 and 4.1). They first maximize the approximate likelihood, that is $\sum_i \log \hat f_X(x_i)$, over $(\mu, \log\sigma^2, \log\alpha)$ with the simplex method of Nelder and Mead (1965). Started at that fit, the function `nlminb` of R then maximizes the exact likelihood. The logarithms remove the constraints on the parameters and improve convergence. The scheme converged for all data sets the authors had met, among them thousands of simulated and real microarrays.
- **Heuristic estimators** (Section 1). RMA smooths the histogram of the observed intensities and splits the distribution at its mode. RMA-mean and RMA-75 split it at its mean and at its 75th percentile instead, and then apply a one-step correction.
- **Comparison** (Sections 4.2 and 5). In the authors' simulations exact maximum likelihood gave the most accurate parameter estimates, which according to them makes the computed log-ratios of expression more precise. The fit with $\hat f_X$ came very close, and the heuristic estimators were markedly less accurate. This is not an error bound: the source gives no bound on the error of $\hat f_X$ and no range of validity.

## Related topics

- [Normal–exponential convolution density and signal posterior mean](normexp-convolution-density-and-signal-posterior-mean.md): for $\theta < 1/\alpha$, $K(\theta) = K_0(\theta)$.
- [Has Deriv At cumulant](../has-deriv-at-cumulant.md): for $\theta < 1/\alpha$, $K_0'(\theta) = \mu + \sigma^2\theta + \alpha/(1 - \alpha\theta)$.
- [Iterated Deriv two](../iterated-deriv-two.md): for $\theta < 1/\alpha$, $K_0''(\theta) = \sigma^2 + \alpha^2/(1 - \alpha\theta)^2$.
- [Iterated Deriv two pos](../iterated-deriv-two-pos.md): for $\theta < 1/\alpha$, $K_0''(\theta) > 0$.
- [Iterated Deriv add three](../iterated-deriv-add-three.md): for $\theta < 1/\alpha$ and $r \ge 3$, $K_0^{(r)}(\theta) = (r-1)!\, \alpha^r/(1 - \alpha\theta)^r$.
- [Strict Mono On deriv](../strict-mono-on-deriv.md): $K_0'$ is strictly increasing on $(-\infty, 1/\alpha)$.
- [Saddlepoint iff](../saddlepoint-iff.md): for every real $x$ and $\theta$, the conditions $\theta < 1/\alpha$ and $K_0'(\theta) = x$ hold exactly when $\theta = \hat\theta$.
- [Roots straddle pole](../roots-straddle-pole.md): $\hat\theta < 1/\alpha < \big((\sigma^2 + \alpha y) + \sqrt{(\sigma^2 - \alpha y)^2 + 4\sigma^2\alpha^2}\big)/(2\sigma^2\alpha)$.
- [Saddlepoint rationalized](../saddlepoint-rationalized.md): $\hat\theta = 2(y - \alpha)/\big(\sigma^2 + \alpha y + \sqrt{(\sigma^2 - \alpha y)^2 + 4\sigma^2\alpha^2}\big)$.
- [Density Approx eq](../density-approx-eq.md): with $q = \alpha/(1 - \alpha\hat\theta)$, $H = \sigma^2 + q^2$ and $u = q^2/H$, $T_{K_0}(\hat\theta, x) = \exp\big(K_0(\hat\theta) - \hat\theta x\big)/\sqrt{2\pi H} \cdot \exp(3u^2/4 - 5u^3/6)$.
- [Density Approx pos](../density-approx-pos.md): $T_{K_0}(\hat\theta, x) > 0$.
- [Log density Approx](../log-density-approx.md): with $q$, $H$ and $u$ as above, $\log T_{K_0}(\hat\theta, x) = (\mu - x)\hat\theta + \sigma^2\hat\theta^2/2 - \log(1 - \alpha\hat\theta) - \log(2\pi H)/2 + 3u^2/4 - 5u^3/6$.

## Sources

- J. D. Silver, M. E. Ritchie and G. K. Smyth, "Microarray background correction: maximum likelihood estimation for the normal–exponential convolution", Biostatistics 10 (2009), <https://doi.org/10.1093/biostatistics/kxn042> (PMC2648902): Section 2.2 for the cumulant generating function, the second-order Edgeworth expansion, the approximation and the saddle-point equation (2.5); Sections 1, 2.3, 4.1, 4.2 and 5 and the supplementary material's section "Locating the saddlepoint" for the remarks. The main text does not print the closed form of $\hat\theta$; the theorem's Lean proof settles the one above.

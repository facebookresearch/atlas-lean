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

The source's claims beyond the statement above. On the exact density, Section 2.2: "MLE requires the marginal density (2.3), which turns out to be difficult to compute with full relative accuracy in floating-point arithmetic, due to subtractive cancelation affecting both factors in the expression." Section 1: "The saddle-point approximation avoids the sensitivity of the likelihood function by providing a closed-form expression for the probability density on the log-scale, ensuring good relative accuracy." On the approximation, Section 2.2: "The approximation is attractive because it typically remains accurate far into the tails of the distribution." On the saddle point, Section 2.2: "The key feature which makes the saddle-point approximation so effective is its ability to choose $\theta$ to make the Edgeworth expansion as accurate as possible for each $x$, by choosing $\theta$ so that $x$ is the mean of the distribution" and "Although this equation has a simple analytic solution, computing the solution is subject to catastrophic subtractive cancelation for certain values of $\sigma$ and $\alpha$." and the supplementary material, section "Locating the saddlepoint": "A bounded root-finding procedure is therefore applied to locate the saddlepoint." and Section 1: "This article provides a globally convergent iterative scheme that locates the saddle point to full accuracy in floating-point arithmetic in all cases." On estimation, Section 2.3: "Next, the saddle-point approximation to the likelihood is maximized using the Nelder–Mead (1965) simplex algorithm. Finally, using the saddle-point estimates as starting values, the exact likelihood is maximized using the nlminb function of R" and "Optimizing the likelihood with respect to $\log\alpha$ and $\log\sigma^2$, rather than $\alpha$ and $\sigma^2$, avoids parameter constraints and improves convergence."; Section 4.1: "The estimation scheme outlined in Section 2.3 has proved to be extremely reliable. It has converged successfully for all data sets the authors have encountered so far, including thousands of simulated and real microarrays."; Section 5: "In this article, we have shown that exact MLE gives the most accurate estimation of the normexp parameters, which translates into higher precision for the computed log-ratios of expression. The saddle-point approximation is a very close competitor. The heuristic normexp estimators are markedly poorer in estimation accuracy." The heuristic estimators are those of Section 1: RMA "uses simple heuristic estimators obtained by smoothing the histogram of observed intensities and partitioning the distribution about its mode", and the RMA-mean and RMA-75 methods "partition the distribution about its mean (the “RMA-mean” method) or 75th percentile (the “RMA-75” method) and then apply a 1-step correction." The accuracy comparison rests on the simulation study of Section 4.2. The source gives no error bound and no range of validity for the approximation; it cites Barndorff-Nielsen and Cox (1981, pp. 104 and 106) for the method.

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

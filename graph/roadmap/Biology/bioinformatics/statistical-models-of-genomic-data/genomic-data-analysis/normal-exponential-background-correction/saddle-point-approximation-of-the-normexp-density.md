# Saddle-point approximation of the normal–exponential density

Let $\sigma > 0$ and $\alpha > 0$, and let $X = B + S$ with $B \sim \mathcal{N}(\mu, \sigma^2)$ and $S$ exponential with mean $\alpha$, independent. Let $K$ be the cumulant generating function of $X$.

**Saddle point.** For each observation $x$ and every real $\theta$, the conditions $\theta < 1/\alpha$ and $K'(\theta) = x$ hold exactly when $\theta = \hat\theta$, where, with $y = x - \mu$,

$$\hat\theta = \frac{(\sigma^2 + \alpha y) - \sqrt{(\sigma^2 - \alpha y)^2 + 4 \sigma^2 \alpha^2}}{2 \sigma^2 \alpha} .$$

**Approximation.** For a function $F$ and a tilt $t$, write

$$T_F(t, x) = \frac{\exp\big(F(t) - t x\big)}{\sqrt{2\pi F''(t)}} \exp\!\left(\frac{\rho_4}{8} - \frac{5 \rho_3^2}{24}\right), \qquad \rho_r = \frac{F^{(r)}(t)}{F''(t)^{r/2}} ,$$

the second-order saddle-point (tilted Edgeworth) formula. The saddle-point approximation $\hat f_X(x) = T_K(\hat\theta, x)$ of the density of $X$ at $x$ equals $T_{K_0}(\hat\theta, x)$ for the explicit function $K_0(\theta) = \mu\theta + \tfrac{1}{2}\sigma^2\theta^2 - \log(1 - \alpha\theta)$.

## Related topics

- [Normal–exponential convolution density and signal posterior mean](normexp-convolution-density-and-signal-posterior-mean.md): for $\theta < 1/\alpha$, $K(\theta) = \mu\theta + \tfrac{1}{2}\sigma^2\theta^2 - \log(1 - \alpha\theta)$.

## Sources

- J. D. Silver, M. E. Ritchie and G. K. Smyth, "Microarray background correction: maximum likelihood estimation for the normal–exponential convolution", Biostatistics 10 (2009), Sections 2.2–2.3, <https://doi.org/10.1093/biostatistics/kxn042> (PMC2648902).

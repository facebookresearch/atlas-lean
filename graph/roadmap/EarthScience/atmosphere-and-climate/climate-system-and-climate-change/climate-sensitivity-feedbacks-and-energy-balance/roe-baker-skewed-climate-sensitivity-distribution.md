# Roe–Baker skewed distribution of equilibrium climate sensitivity

If equilibrium sensitivity is $S = S_0/(1 - f)$ and the feedback factor $f$ is Gaussian conditioned on $f < 1$, then $S$ has an explicit density that decays only like $S^{-2}$ in its upper tail, so its mean is infinite, and equal-probability feedback intervals on either side of the Gaussian centre map to a strictly longer sensitivity interval above than below.

Let $S_0 > 0$ be the no-feedback warming and $f$ the total feedback factor (the feedback gain of the [linear climate feedback decomposition](../../radiative-convective-equilibrium/linear-climate-feedback-decomposition.md)), so that the [equilibrium climate sensitivity](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md) is $S = S_0/(1 - f)$ for $f < 1$. Model the uncertainty in $f$ as normal with mean $\bar{f} \in \mathbb{R}$ and standard deviation $\sigma_f > 0$, conditioned on the stable range $f < 1$, which has probability $Z = \Phi_{\mathcal{N}}\bigl((1 - \bar{f})/\sigma_f\bigr) \in (0, 1)$, where $\Phi_{\mathcal{N}}$ is the standard normal distribution function.

**Theorem.** Then $S$ is supported on $(0, \infty)$ with density

$$
h(S) = \frac{1}{Z\,\sigma_f\sqrt{2\pi}}\,\frac{S_0}{S^2}\,\exp\!\left(-\frac{\bigl(1 - \bar{f} - S_0/S\bigr)^2}{2\sigma_f^2}\right), \qquad S > 0,
$$

and the following hold.

**Upper tail.** $S^2 h(S) \to S_0\,e^{-(1 - \bar{f})^2/(2\sigma_f^2)}/(Z\sigma_f\sqrt{2\pi}) > 0$ as $S \to \infty$, so $P(S > s)$ decays like $s^{-1}$ and $E[S] = \infty$; every moment of order at least one diverges, so the moment skewness is undefined and the asymmetry is a property of the tails and quantiles.

**Lower tail.** $h(S) \to 0$ as $S \to 0^+$ faster than any power of $S$.

**Quantiles.** For $p \in (0, 1)$ the $p$-quantile of $S$ is $Q_S(p) = S_0/\bigl(1 - \bar{f} - \sigma_f\Phi_{\mathcal{N}}^{-1}(pZ)\bigr)$.

**Asymmetry.** For every $\delta > 0$ with $\bar{f} + \delta < 1$, the adjacent feedback intervals on either side of the unconditioned Gaussian centre $\bar{f}$ (not the median of the truncated law), $[\bar{f} - \delta, \bar{f}]$ and $[\bar{f}, \bar{f} + \delta]$ have equal probability, but their images satisfy

$$
\frac{S_0}{1 - \bar{f} - \delta} - \frac{S_0}{1 - \bar{f}} > \frac{S_0}{1 - \bar{f}} - \frac{S_0}{1 - \bar{f} + \delta}.
$$

**Amplification.** $dS/df = S^2/S_0$, so an infinitesimal feedback perturbation $df$ changes $S$ by $(S^2/S_0)\,df$ to first order: the local sensitivity to feedback uncertainty grows quadratically with $S$.

Proof sketch: $f \mapsto S_0/(1 - f)$ is a smooth increasing bijection from $(-\infty, 1)$ onto $(0, \infty)$ with inverse $f = 1 - S_0/S$ and Jacobian $S_0/S^2$, which gives $h$ by change of variables. The exponential factor tends to $e^{-(1 - \bar{f})^2/(2\sigma_f^2)}$ as $S \to \infty$, giving the $S^{-2}$ tail and divergence of $\int^\infty S\,h(S)\,dS$; as $S \to 0^+$ the exponent behaves like $-S_0^2/(2\sigma_f^2 S^2)$. The quantile formula inverts the truncated distribution function $\Phi_{\mathcal{N}}\bigl((f - \bar{f})/\sigma_f\bigr)/Z$ of $f$ and applies the increasing map. The interval inequality is strict convexity of $f \mapsto S_0/(1 - f)$ on $(-\infty, 1)$, and the conditioning rescales both equal-probability intervals by the same factor $1/Z$.

Assumptions: the linear feedback framework with a fixed $S_0$, a Gaussian model for $f$, and exclusion of $f \ge 1$ (no finite stable equilibrium); Roe and Baker's point is that, for a stable centre $\bar{f} < 1$, reducing $\sigma_f$ narrows the ordinary quantile ranges but cannot remove the long upper tail; if $\bar{f} > 1$, the truncated law instead concentrates toward the pole $f = 1$ as $\sigma_f \to 0$ and sensitivities grow rather than narrow.

## Depends on

- [Equilibrium climate sensitivity and the feedback gain](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md)
- [Linear climate feedback decomposition and feedback gain](../../radiative-convective-equilibrium/linear-climate-feedback-decomposition.md)

## Proof depends on

- [Equilibrium climate sensitivity and the feedback gain](../../radiative-convective-equilibrium/equilibrium-climate-sensitivity-and-feedback-gain.md)

## Sources

- G. H. Roe and M. B. Baker, Why Is Climate Sensitivity So Unpredictable?, Science 318 (2007), 629–632, [DOI:10.1126/science.1144735](https://doi.org/10.1126/science.1144735)

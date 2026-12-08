# Shares of trait variance under the pleiotropic scaling model

The pleiotropic scaling
model of Eyre-Walker, *PNAS* 107 (2010), 1752–1756,
https://doi.org/10.1073/pnas.0906182107, Model equations 1, 3, 6 and 7, Results and Discussion.

For $0 < N_e$, $0 < c$, $0 \le \tau$, $0 \le \sigma$, and a measurable $g$, nonnegative on
$(0, \infty)$ with $\int_{(0, \infty)} g = 1$, such that
$g(S)\, \mathrm{varianceWeight}(\tau, S, x)$ is integrable in $S > 0$ for each $x \in (0, 1)$ and
jointly on $(0, \infty) \times (0, 1)$, and with $0 < \mathrm{baseTotal}(g, \tau)$, the following
hold. For $S > 0$ and $n = 0, 1, 2$ the genotype fitnesses are $1 - n S / (4 N_e)$. For $S > 0$ and
both values of the flag $\mathit{fitness}$, $\mathrm{effectSecondMoment}(\mathit{fitness}, \tau,
\sigma, S) = (1 + \sigma^2) S^{2\tau}$. For $S \ge 0$ and $0 < x < 1$,
$\mathrm{selectionGreen}(-S/2, p, x) / p$ tends to $\mathrm{mutationSojourn}(S, x)$ as $p \to 0^+$,
and $\mathrm{mutationSojourn}(S, x)$ equals $2 (e^{-Sx} - e^{-S}) / ((1 - e^{-S}) x (1 - x))$ for
$S > 0$ and $2 / x$ for $S = 0$. Also, for both values of $\mathit{fitness}$ and $0 < x < 1$,
$\mathrm{traitSpectrum}(g, c, \tau, \sigma, x, \mathit{fitness}) = c (1 + \sigma^2)\,
\mathrm{baseSpectrum}(g, \tau, x)$, and $\mathrm{traitTotal}(g, c, \tau, \sigma, \mathit{fitness}) =
c (1 + \sigma^2)\, \mathrm{baseTotal}(g, \tau)$. So $\mathrm{normalizedSpectrum}(g, c, \tau, \sigma,
x, \mathit{fitness}) = \mathrm{baseSpectrum}(g, \tau, x) / \mathrm{baseTotal}(g, \tau)$ for
$0 < x < 1$ does not depend on $\sigma$, and for $\tau = 1$ it equals the fitness case with
$\tau = 1$, $\sigma = 0$.

A stationary diploid Wright–Fisher population has semidominant deleterious alleles with fitnesses
$1$, $1 - s$, $1 - 2s$ and additive trait effects $0$, $z$, $2z$, where $S = 4 N_e s$, and
$z = \delta S^{\tau} (1 + \varepsilon)$ with a random sign $\delta$, an exponent $\tau$ and Gaussian
noise $\varepsilon$. The trait is not itself selected. The product noise law gives independent
Gaussian noise and an independent fair sign (fixed positive sign for the fitness comparison). The
conditional moment is specified at each positive strength by integrating this law. The entrance
normalization of the existing diffusion Green function specifies mutation input. This is an analytic
diffusion/balance statement, without constructing a stochastic population.

The density and integrability assumptions ensure finite variance; positive noise-free total
variance makes normalization meaningful. They do not assume the claimed moment or spectrum.
At $\tau = 0$ the full effect law is independent of strength. For $\tau = 0$ and Gamma shape $0.20$
with means $30$ and $3000$, at every frequency cutoff $a \in (0, 1)$, nearly-neutral strengths
$S \le 1$ supply more than half the variance above $a$. For $\tau = 0$, each such cutoff and each of
these means, the high-frequency share is antitone in shape on the explicit interval
$[0.20, \infty)$. These Gamma refinements make precise the neutral/nearly-neutral interpretation and
the shape comparison accompanying the source's Figure 3.

For $\tau = 1$ in the Gamma family with shape $0.20$, for every cutoff $a \in (0, 1)$ there is a
positive large-mean threshold $M$, allowed to depend on $a$, such that all $m \ge M$ put more than
half the total variance at frequencies $(0, a)$ and strengths $S > 1$. The variance share at common
frequencies $[a, 1)$ is less than half. Thus the rare-frequency concentration holds for arbitrarily
small positive cutoffs. Strong selection means $S > 1$, the scaled drift/selection boundary, and
'most' means strictly more than half.

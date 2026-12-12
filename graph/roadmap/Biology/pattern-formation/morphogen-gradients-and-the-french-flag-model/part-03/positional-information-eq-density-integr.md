# Positional information as a nested density integral

Fix an integer $k \ge 1$ and a length $L > 0$. Let $\mu$ be the joint law of an embryonic position
$x \in [0, L]$ and a noisy, possibly multigene readout $g \in \mathbb{R}^k$, with normalized
measurable densities: a prior $p_X$ on $[0, L]$ (possibly nonuniform), a conditional readout density
$p(g \mid x)$ and the readout marginal $p_G(g) = \int_0^L p(g \mid x)\, p_X(x)\, dx$. If $\mu$ is
absolutely continuous with respect to the product of its marginals and the stated integrability
conditions hold, then the mutual information of $\mu$, in bits, is finite, equals the nested
density-ratio integral
$\int_0^L p_X(x) \int_{\mathbb{R}^k} p(g \mid x) \log_2 \frac{p(g \mid x)}{p_G(g)}\, dg\, dx$, and
is nonnegative.

For a scalar readout ($k = 1$) with the uniform prior $p_X = 1/L$ and a Gaussian conditional density
with mean $m(x)$ and standard deviation $\sigma(x)$, where $m$ is smooth and strictly monotone on
$[0, L]$ with $m'(x) \ne 0$ there, $\sigma$ is measurable and positive on $[0, L]$, and
$\log_2\bigl(\sqrt{2 \pi e}\, \sigma_x(x)\bigr)$ is integrable on $[0, L]$: the local positional
error $\sigma_x(x) = \sigma(x)/|m'(x)|$ is positive on $[0, L]$, its local Gaussian error entropy is
integrable on $[0, L]$, and the Gaussian approximation of the positional information equals
$\log_2 L - \frac{1}{L} \int_0^L \log_2\bigl(\sqrt{2 \pi e}\, \sigma_x(x)\bigr)\, dx$.

Scope: the approximation is intended for the regime $\sigma(x) \ll |m'(x)|\, L$; no small-noise
cutoff or approximation-error bound is asserted, and the approximation is not identified with the
exact mutual information.

## Sources

- J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor and W. Bialek, "Positional information, in bits", PNAS 110(41) (2013), 16301–16308, Eqs. (1)–(4), https://doi.org/10.1073/pnas.1315642110.
- G. Tkačik and T. Gregor, "The many bits of positional information", Development 148(2) (2021), dev176065, Box 1, https://doi.org/10.1242/dev.176065.

# Gaussian smoothing of a density improves the Markov tail by a logarithmic factor

Let $f\ge0$ have integral one under the standard normal law. Smooth it by averaging at
mean $rx$ and variance $1-r^2$ for $0\lt r<1$. Write $c=\sqrt{1-r^2}$. For $ct>1$, the
standard Gaussian mass on which the smoothed value exceeds $t$ is at most
$1/(\sqrt\pi\,ct\sqrt{\ln(ct)})$. In particular, $t$ times this probability tends to zero.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Exercise 11.31(a–f,h), pp. 378–379, which asks for an improved Markov tail for a Gaussian-smoothed nonnegative density. The explicit finite-threshold bound via a pointwise kernel estimate is proved here; the tightness construction in part (g) is not claimed.

# Recurrent selective sweeps give a Λ-coalescent limit

Recurrent selective sweeps can change the form of the genealogy. Durrett and Schweinsberg (2005, Theorem 2.2) consider a Moran population of size $2N$ whose chromosome is the segment $[-L, L]$, in which beneficial mutations with selective advantage $s \in [0, 1]$ arise at position $x \in [-L, L]$ according to a Poisson process on $\mathbb R \times [-L, L] \times [0, 1]$ with intensity $\lambda \times \mu_N$, for $\lambda$ Lebesgue measure and $\mu_N$ a finite measure on $[-L, L] \times [0, 1]$, and the recombination probability between position $x$ and the sampled site $0$ is $r_N(x)$, where $r_N : [-L, L] \to [0, 1]$ has $r_N(0) = 0$ and is nonincreasing on $[-L, 0]$ and nondecreasing on $[0, L]$; a point of the Poisson process produces a beneficial mutation only when no other beneficial mutation is present in the population, and points arriving during a sweep are discarded (Section 2.2). Let $\mu$ be a finite measure on $[-L, L] \times [0, 1]$ and let $r : [-L, L] \to [0, \infty)$ be a bounded continuous function with $r(0) = 0$ that is nonincreasing on $[-L, 0]$ and nondecreasing on $[0, L]$. If $N\mu_N \to \mu$ weakly and $(\log 2N)r_N \to r$ uniformly, then the ancestral partition of a sample, with time sped up by $N$, converges in finite-dimensional distributions to the [$\Lambda$-coalescent](../../../coalescent-theory/multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md) with $\Lambda = \delta_0 + x^2\eta(dx)$, where $\eta$ is the measure on $(0, 1]$ with $\eta([y, 1]) = \int s\,\mathbf 1\{e^{-r(x)/s} \ge y\}\,\mu(dx \times ds)$ for $y \in (0, 1]$; convergence in the Skorokhod topology fails because several transitions occur during each short sweep. Sweeps thus add multiple mergers on the same time scale as Kingman's binary mergers, while a rate of sweeps of smaller order makes the multiple mergers disappear in the limit. The reduction of neutral diversity by background selection, by contrast, acts as a reduction of the effective size ([background selection on a uniformly recombining chromosome](../../../population-genetics/mutation-selection-balance/background-selection-on-a-uniformly-recombining-chromosome.md)), and the pairwise coalescence rate forced by sweeps is the [coalescence rate from recurrent selective sweeps](../coalescence-rate-from-recurrent-selective-sweeps.md).

## Depends on

- [The Λ-coalescent on the natural numbers](../../../coalescent-theory/multiple-merger-coalescents/speed-of-coming-down-from-infinity/lambda-coalescent-on-n-as-a-time-indexed-cadlag.md)
- [Pitman's merger rate](../../../coalescent-theory/coalescents/merger-rate.md)

## Proof depends on

- [Convergence of weighted sweep integrals](weighted-sweep-integral-convergence.md)

## Expansion

The [single-site example](single-site-recurrent-sweep-measure.md) and the [uniform-location example](uniform-location-recurrent-sweep-density.md) compute the measures in Theorem 2.2 for two choices of mutation measure. [Convergence of weighted sweep integrals](weighted-sweep-integral-convergence.md) supplies the measure-convergence step in the proof of that theorem. The remaining steps are the coupling between the Moran genealogy and the approximating coalescent, the finite-population approximation by simultaneous multiple mergers, and the consequences for the site-frequency spectrum of a Kingman time change versus multiple mergers.

## Sources

- R. Durrett and J. Schweinsberg, A coalescent model for the effect of advantageous mutations on the genealogy of a population, Stochastic Process. Appl. 115 (2005), 1628–1657, Sections 2.2–2.3 and Theorem 2.2. <https://arxiv.org/abs/math/0411071>

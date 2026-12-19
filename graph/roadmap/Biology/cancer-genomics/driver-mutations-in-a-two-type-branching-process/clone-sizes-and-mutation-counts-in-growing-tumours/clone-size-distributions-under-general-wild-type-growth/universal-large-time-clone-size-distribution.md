# Universal large-time clone size distribution under general wild-type growth

Nicholson and Antal's model is represented by the following definitions and basic results:

- A [general wild-type growth function](../../is-growth-function.md) is positive, continuous and
  monotone after time zero, vanishes before time zero, and has a positive finite backward ratio limit.
  Its [growth exponent exists](../../exists-tendsto-log-div.md), and the
  [backward ratio has exponential form](../../tendsto-ratio.md).
- The [expected clone count at unit mutation rate](../../clone-mass.md), the
  [clone-size law](../../clone-pmf.md), and its [generating function](../../clone-gf.md) average a
  birth-death clone over its initiation time. The [birth-death generating function](../../bd-gf.md)
  uses [the variable $\xi$](../../xi.md). The resulting masses
  [sum to one](../../has-sum-clone-pmf.md), and their
  [power series is the clone generating function](../../has-sum-clone-pmf-mul-pow.md).
- The [integral generating-function limit](../../limit-gf.md) and the
  [integral probability-mass limit](../../limit-mass.md) package the universal large-time limits.

The large-time conclusions are split into one page per result:

- The [scaled clone generating function has a universal limit](../../tendsto-clone-gf.md). For
  positive growth exponent, the [unscaled generating function converges](../../tendsto-clone-gf-of-pos.md),
  and the limit has a [hypergeometric form](../../limit-gf-eq-hypergeometric.md) when
  $|\xi| < 1$.
- The [scaled clone-size probabilities have universal limits](../../tendsto-clone-pmf.md). For
  [positive growth exponent](../../tendsto-clone-pmf-of-pos.md), the probabilities converge
  without scaling; the [zero-growth-exponent case](../../tendsto-clone-pmf-of-zero.md) has the
  harmonic scaled limit.
  The explicit [hypergeometric probability law](../../tendsto-clone-pmf-hypergeometric.md) is a
  wanted theorem.
- The limiting mass has a [power-law tail](../../tendsto-rpow-mul-limit-mass.md). The
  [mean and variance regimes](../../clone-moments-regimes.md) are a wanted theorem.

## Remarks

The source's claims beyond the statement above.

- For the total mutant count, Section 3 says, “As such, $B_t$ is a compound Poisson random
  variable,” and gives its generating function (p. 2248, Eq. (10)). The repository has a general
  [compound Poisson law on $\mathbb N$](../../compound-poisson-law.md), but no page applying it to
  this total-mutant model.
- Proposition 1 says, “For a small expected number of initiated clones, conditioned on survival,
  the size of a single clone and the total number of mutants are approximately equal in
  distribution” (p. 2249).
- Section 3 opens, “This section is related to the classic Luria–Delbrück problem” (p. 2248). The
  repository separately defines the
  [Luria–Delbrück distribution](../../../../population-genetics/luria-delbr-ck-distribution/ld-pmf.md).

## Sources

- M. D. Nicholson and T. Antal, *Universal Asymptotic Clone Size Distribution for General
  Population Growth*, *Bulletin of Mathematical Biology* 78 (2016), 2243–2276,
  <https://doi.org/10.1007/s11538-016-0221-x>, PMCID: PMC5090018.

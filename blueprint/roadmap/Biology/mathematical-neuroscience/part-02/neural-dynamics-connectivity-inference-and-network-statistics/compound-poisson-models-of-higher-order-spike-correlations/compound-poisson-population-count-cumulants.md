# Compound Poisson population count cumulants

This page is about a compound Poisson process model of $N$ correlated spike trains, in which spikes are inserted together into several trains. It answers how the cumulants of the binned population spike count relate to the parameters of the model.

**Setting.** Let $X_1,\dots,X_N$ be the spike counts of $N$ neurons in a time bin of width $h$. Let $Z = \sum_{i=1}^N X_i$ be the population count, with $m$-th cumulant $\kappa_m[Z]$.

**Compound Poisson process.** Let a carrier Poisson process have rate $\nu$. At each carrier event, an amplitude $a \in \{1,\dots,N\}$ is drawn independently from an amplitude distribution $f_A$. A spike is then inserted simultaneously into $a$ of the $N$ processes $x_1(t),\dots,x_N(t)$. The population process is $z(t) = \sum_i x_i(t)$. Write $\mu_m = \sum_{a} a^m f_A(a)$ for the $m$-th moment of $f_A$.

**Theorem.** For a CPP with amplitude distribution $f_A$ and carrier rate $\nu$, and the counts $X_i$ obtained with bin width $h$,

$$\kappa_m[Z] = \mu_m\,\nu\,h \qquad (m \ge 1).$$

If $\xi \le N$ is the maximal correlation order, i.e. $f_A(a) = 0$ for $a > \xi$, and $\nu_a = \nu f_A(a)$ is the rate of events of amplitude $a$, then

$$\kappa_m[Z] = \sum_{a=1}^{\xi} a^m\,\nu_a\,h .$$

## Depends on

- [Poisson process](../../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Poisson process](../../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)

## Expansion

$Z$ counts the carrier events in the bin, weighted by their amplitudes. So $Z$ is a compound Poisson variable with Poisson mean $\nu h$ and jump law $f_A$, and its cumulants are $\nu h\,\mathbb{E}[A^m]$. Because the counts are binned, the result does not depend on exact synchrony: jitter that is small relative to $h$ leaves the cumulants essentially unchanged. The CuBIC test uses the linear system $\kappa_m[Z] = \sum_a a^m \nu_a h$ with $\nu_a \ge 0$. If the empirical cumulants up to order $m$ are incompatible with any nonnegative rates supported on $a \le \xi$, then correlations of order greater than $\xi$ must be present. The cited paper extends this inference to non-stationary carrier rates.

## Sources

- B. Staude, S. Grün, S. Rotter, "Higher-order correlations in non-stationary parallel spike trains: statistical modeling and inference", Frontiers in Computational Neuroscience 4 (2010) 16, Theorem 2, Eqs. (3)–(4), <https://doi.org/10.3389/fncom.2010.00016>, PMCID PMC2906200.

# General linear neutrality tests and weight-consistent scaling

Let $\xi_i$ ($1 \le i \le n-1$) be the unfolded site frequency spectrum of a sample of $n$ sequences: the number of segregating sites at which the derived allele is carried by exactly $i$ of the sequences, a random variable whose law under the neutral model is $\mu$. For real weights $\Omega_i$, the **general linear neutrality test** is the statistic

$$T_\Omega = \frac{\sum_{i=1}^{n-1} i\,\Omega_i\,\xi_i}{\sqrt{\operatorname{Var}_\mu\!\left(\sum_{j=1}^{n-1} j\,\Omega_j\,\xi_j\right)}}.$$

The variance in the denominator is a number computed under $\mu$, so $T_\Omega$ is a statistic of the spectrum, which can also be evaluated under other laws of $\xi$. When that variance is $0$, $T_\Omega = 0$ (division by zero gives zero); the variance is also read as $0$ when the numerator is not square integrable. It is a neutrality test when $\sum_{i=1}^{n-1} \Omega_i = 0$.

**Properties.** Under the neutral means $E(\xi_i) = \theta L / i$ of the [expected site frequency spectrum](../../coalescent-theory/site-frequency-spectrum/expected-site-frequency-spectrum/integral-sfs.md), with $L$ the sequence length and $\theta$ the scaled mutation rate per base:

- if each $\xi_i$ is integrable with that mean and $\sum_i \Omega_i = 0$, then [$E(T_\Omega) = 0$](integral-linear-neutrality-test.md), and [$\operatorname{Var}_\mu(T_\Omega) = 1$](variance-linear-neutrality-test.md) when the numerator has nonzero variance; under Kingman's coalescent the test is [centred](integral-linear-neutrality-test-kingman.md), and it has [variance one](variance-linear-neutrality-test-kingman.md) when $\theta > 0$ and some weight is nonzero;
- when $\theta L \ne 0$, [the linear statistics of the spectrum with mean $0$ and variance $1$ are exactly the tests $T_\Omega$](exists-linear-neutrality-test-eq-iff.md) whose weights sum to $0$ and whose numerator has nonzero variance, and [weights multiplied by a common factor $c > 0$ give the same test](linear-neutrality-test-const-mul.md);
- for $L > 0$, [the test with $\Omega_i = \omega_i - \omega'_i$ is the standardized difference](linear-neutrality-test-sub.md) of $\hat\theta_\omega = L^{-1}\sum_i i\,\omega_i\,\xi_i$ and $\hat\theta_{\omega'}$, which are unbiased estimators of $\theta$ when $\sum_i \omega_i = \sum_i \omega'_i = 1$.

**Weight-consistent scaling.** A family of weights indexed by $n$ is weight-consistent if, for a fixed weight function $\Omega(f)$ of the frequency $f \in (0, 1)$, $\Omega_i^{(n)} \simeq \Omega(i/n)$. Two implementations are the centred weights and the normalized weights

$$\Omega_i^{(n)} = \Omega\!\left(\tfrac{i}{n}\right) - \frac{1}{n-1}\sum_{j=1}^{n-1}\Omega\!\left(\tfrac{j}{n}\right)
\quad\text{and}\quad
\Omega_i^{(n)} = \frac{\omega(i/n)}{\sum_{j=1}^{n-1}\omega(j/n)} - \frac{\omega'(i/n)}{\sum_{j=1}^{n-1}\omega'(j/n)}.$$

The centred weights [sum to $0$](sum-centred-weights.md), and so do the normalized weights [when both normalizing sums are nonzero](sum-normalized-weights.md). For weight functions of bounded variation on $[0, 1]$, with $\int_0^1 \Omega = 0$ and $\int_0^1 \omega = \int_0^1 \omega' = 1$, there is a constant $C$ such that [the centred weights are within $C/n$ of $\Omega(i/n)$](exists-abs-centred-weights-sub-le.md) for every $n \ge 2$; and for all large $n$, [$n$ times the normalized weights are within $C/n$ of $\omega(i/n) - \omega'(i/n)$](exists-abs-mul-normalized-weights-sub-le.md) and [differ by at most $C/n$ from the centred weights of $\omega - \omega'$](exists-abs-mul-normalized-weights-sub-ce.md), for $1 \le i \le n - 1$ and some constant $C$. A weight function that diverges like $1/f$ near $f = 0$, such as Watterson's $\omega'(f) = 1/(f\log N)$ with its cutoff at the inverse population size $1/N$, carries the cutoff as a constant factor: [the normalized weights do not change when $\omega$ and $\omega'$ are multiplied by nonzero constants](normalized-weights-const-mul.md), whereas for $n = 4$ [the centred weights of $2(1-f) - c/f$ for two different values of $c$ are not multiples of each other](not-exists-centred-weights-four-eq-const.md). For example, for $n \ge 2$, [Fay and Wu's $H$](linear-neutrality-test-fay-wu-h.md) is the test of the normalized weights of $\omega(f) = 1$ and $\omega'(f) = 2f$, and of the centred weights of $\Omega(f) = 1 - 2f$.

## Sources

- S. E. Ramos-Onsins, G. Marmorini, G. Achaz and L. Ferretti, "A general framework for neutrality tests based on the site frequency spectrum", *Genes* 14 (2023), 1714, Section 1, Eq. (1), Sections 2.1–2.2 (including Section 2.2.2 on divergent weights), Eqs. (3)–(11), and Appendix A.1, Theorem A1. <https://doi.org/10.3390/genes14091714> (PMC10531300). The source states that the two weight-consistent forms differ by $O(1/n)$ for bounded, piecewise continuous weight functions (Section 2.2.1); the bounds above, for weight functions of bounded variation on $[0, 1]$, are derived here.
- G. Achaz, "Frequency spectrum neutrality tests: one for all and all for one", *Genetics* 183 (2009), 249–258.

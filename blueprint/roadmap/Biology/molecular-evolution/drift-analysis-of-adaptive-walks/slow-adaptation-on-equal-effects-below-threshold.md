# Slow adaptation on equal effects below threshold

This page asks what happens to a monomorphic population in the weak-mutation regime on the equal-effects additive landscape when selection strength stays below a logarithmic threshold in the number of sites: how the drift behaves near the peak, and how long reaching the peak takes.

**Model.** A monomorphic population of size $N$ has genotype $x \in \{0,1\}^n$. Each step a uniformly random site is mutated, and the mutant replaces the resident with Kimura's fixation probability

$$p_{\mathrm{fix}}(\Delta f) = \frac{1 - e^{-2\beta\Delta f}}{1 - e^{-2N\beta\Delta f}},$$

where $\Delta f$ is the fitness difference and $\beta > 0$ the selection strength; time is counted in mutation trials. The equal-effects additive landscape is $f_{\mathrm{eq}}(x) = \sum_i x_i$, with peak the all-ones genotype $1^n$; $0^n$ is the all-zeros genotype, and a genotype's zeros are its sites with $x_i = 0$. $p_{\mathrm{fix}}(1)$ and $p_{\mathrm{fix}}(-1)$ are the fixation probabilities of a mutation that raises or lowers $f_{\mathrm{eq}}$ by one. The time to reach the peak is the number of mutation trials until the resident is $1^n$. $2^{-\Omega(n^{\epsilon/2})}$ stands for a quantity at most $2^{-k n^{\epsilon/2}}$ for some constant $k > 0$.

**Drift.** On $f_{\mathrm{eq}}$ with $x$ ones, the expected progress per trial is

$$\Delta(x) = p_{\mathrm{fix}}(1)\Big[\frac{n-x}{n} - \frac{x}{n}\,e^{-2(N-1)\beta}\Big],$$

using $p_{\mathrm{fix}}(-1)/p_{\mathrm{fix}}(1) = e^{-2(N-1)\beta}$.

**Theorem.** Fix a constant $\epsilon \in (0,1)$. There are $n_0(\epsilon)$ and constants $c', c'' > 0$ such that for every $n \ge n_0(\epsilon)$, if $1 \le N\beta \le \frac{1-\epsilon}{2}\ln n$, then near the peak (at $n - n^{\epsilon/2} \le x < n$) the drift is negative, $\Delta(x) \le -c'\beta n^{\epsilon-1}$, and, started from any genotype with at least $n^{\epsilon/2}$ zeros (for example $0^n$), the time to reach the peak is at least $2^{c'' n^{\epsilon/2}}$ with probability $1 - 2^{-\Omega(n^{\epsilon/2})}$.

The starting condition is needed: the source's proof applies the negative drift theorem (its Appendix C, Theorem 6, which starts from $X_1 \ge b$) to the number of zeros on the interval $[0, n^{\epsilon/2}]$, and from the peak itself the time is $0$, while from one mutation away the first accepted move goes up with probability at least $1/n$. The source's bound $\Delta(x) \le 2\beta n^{\epsilon/2-1}\big[(1-e^{-2})^{-1} - n^{\epsilon/2}(1 - n^{\epsilon/2-1})\big]$ is negative only once $n^{\epsilon/2}(1 - n^{\epsilon/2-1}) > (1-e^{-2})^{-1}$, so "sufficiently large $n$" cannot be dropped: for $n = 8$, $\epsilon = 0.03$, $N = 1000$, $\beta = 0.001$ the hypotheses hold ($N\beta = 1 \le 1.0085$), yet at $x = 7$ the drift is $p_{\mathrm{fix}}(1)\big[\tfrac18 - \tfrac78 e^{-1.998}\big] \approx 1.5 \times 10^{-5} > 0$.

## Depends on

- [Closed form of Kimura's fixation probability](../../population-genetics/moran-model/kimura-fixation-half.md)

## Proof depends on

None.

## Expansion

Below the threshold, deleterious mutations fix often enough that the walk is pushed back in an interval of length $n^{\epsilon/2}$, and the negative drift theorem (with exponentially decaying jump probabilities) gives exponential time.

## Sources

- J. P. Heredia, B. Trubenová, D. Sudholt, T. Paixão, "Selection limits to adaptive walks on correlated landscapes", Genetics 205:803–825 (2017), Results, equal-effects landscape (lower bound below the threshold), and Appendix D, <https://doi.org/10.1534/genetics.116.189340>, PMCID PMC5289853.

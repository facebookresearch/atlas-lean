# Adaptation time on a unimodal landscape

Let $n \ge 0$ and $N \ge 3$ be integers and $\beta \ge 1/2$ a real number. Let $f : \{0,1\}^n \to \mathbb{R}$ be a [unimodal](is-unimodal.md) fitness function on genotypes with $n$ sites: every genotype below the maximum fitness has a mutant of strictly higher fitness that differs from it in one site.

A population of size $N$ with genotype $x$ evolves by the [weak-mutation chain](weak-mutation-matrix.md) with selection strength $\beta$. In each step one of the $n$ sites, chosen uniformly at random, is flipped; the mutant $x'$ replaces $x$ with [probability](p-fix.md) $p_{\mathrm{fix}}(f(x') - f(x))$, and otherwise $x$ stays. Here $p_{\mathrm{fix}}(\Delta f) = (1 - e^{-2\beta\Delta f})/(1 - e^{-2N\beta\Delta f})$ for $\Delta f \ne 0$, and $p_{\mathrm{fix}}(0) = 1/N$.

Let $\delta > 0$ be such that $|f(x') - f(x)| \ge \delta$ for any two genotypes $x$ and $x'$ that differ in one site and have different fitness. When $f$ is not constant, the smallest nonzero fitness difference between two genotypes is such a $\delta$. Let $d$ be a real number with $|f(x) - f(y)| \le d$ for all genotypes $x$ and $y$, such as the largest fitness difference between two genotypes.

Let $c > 1$ be a real number such that

$$2(N-1)\beta\delta \ge \ln\Big[\Big(1 + \frac1\delta\Big)c\,n\Big].$$

Then from every genotype the [expected number of steps](../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time.md) until the population reaches a genotype of maximum fitness is at most

$$\frac{c}{c-1}\cdot\frac{n}{p_{\mathrm{fix}}(\delta)}\cdot\frac{d}{\delta}.$$

For $n = 0$ the condition is read with $\ln 0 = 0$, and both the expected time and the bound are $0$. The source states the bound up to a constant factor, as $O\big(\frac{n}{p_{\mathrm{fix}}(\delta)}\cdot\frac{d}{\delta}\big)$.

## Sources

- J. P. Heredia, B. Trubenová, D. Sudholt, T. Paixão, "Selection limits to adaptive walks on correlated landscapes", Genetics 205:803–825 (2017), Eqs (1)–(2) and (6)–(8), the ridge-function analysis with Fig 4, Appendix B (Lemmas 2–3) and Appendix F (Theorems 12–13), <https://doi.org/10.1534/genetics.116.189340>, PMCID PMC5289853.

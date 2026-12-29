# Drift on a unimodal landscape under strong selection

Let $n \ge 0$ and $N \ge 3$ be integers and $\beta \ge 1/2$ a real number. Let $f : \{0,1\}^n \to \mathbb{R}$ be a [unimodal](is-unimodal.md) fitness function on genotypes with $n$ sites: every genotype below the maximum fitness has a mutant of strictly higher fitness that differs from it in one site.

A population of size $N$ with genotype $x$ evolves by the [weak-mutation chain](weak-mutation-matrix.md) with selection strength $\beta$. In each step one of the $n$ sites, chosen uniformly at random, is flipped; the mutant $x'$ replaces $x$ with [probability](p-fix.md) $p_{\mathrm{fix}}(f(x') - f(x))$, and otherwise $x$ stays. Here $p_{\mathrm{fix}}(\Delta f) = (1 - e^{-2\beta\Delta f})/(1 - e^{-2N\beta\Delta f})$ for $\Delta f \ne 0$, and $p_{\mathrm{fix}}(0) = 1/N$. The [drift](drift.md) $\Delta(x)$ is the expected change of fitness in one step from $x$.

Let $\delta > 0$ be such that $|f(x') - f(x)| \ge \delta$ for any two genotypes $x$ and $x'$ that differ in one site and have different fitness. When $f$ is not constant, the smallest nonzero fitness difference between two genotypes is such a $\delta$.

Let $c > 1$ be a real number such that

$$2(N-1)\beta\delta \ge \ln\Big[\Big(1 + \frac1\delta\Big)c\,n\Big].$$

Then at every genotype $x$ below the maximum fitness,

$$\Delta(x) \ge \Big(1 - \frac1c\Big)\frac{\delta\,p_{\mathrm{fix}}(\delta)}{n}.$$

A constant $f$, and so every $f$ when $n = 0$, has no such genotype. The source states the bound with an unspecified constant $\gamma > 0$ in place of $1 - 1/c$.

## Sources

- J. P. Heredia, B. Trubenová, D. Sudholt, T. Paixão, "Selection limits to adaptive walks on correlated landscapes", Genetics 205:803–825 (2017), Eqs (1)–(2) and (6)–(8), the ridge-function analysis with Fig 4, Appendix B (Lemmas 2–3) and Appendix F (Theorems 12–13), <https://doi.org/10.1534/genetics.116.189340>, PMCID PMC5289853.

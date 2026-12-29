# Adaptation time on the ridge landscape

Let $n \ge 0$ and $N \ge 3$ be integers and $\beta \ge 1/2$ a real number. The [ridge landscape](ridge.md) $f_{\mathrm{ridge}}(x) = \sum_{i=1}^n \prod_{j=1}^i x_j$ gives a genotype $x \in \{0,1\}^n$ the number of its leading ones as fitness.

A population of size $N$ with genotype $x$ evolves on it by the [weak-mutation chain](weak-mutation-matrix.md) with selection strength $\beta$. In each step one of the $n$ sites, chosen uniformly at random, is flipped; the mutant $x'$ replaces $x$ with [probability](p-fix.md) $p_{\mathrm{fix}}(f_{\mathrm{ridge}}(x') - f_{\mathrm{ridge}}(x))$, and otherwise $x$ stays. Here $p_{\mathrm{fix}}(\Delta f) = (1 - e^{-2\beta\Delta f})/(1 - e^{-2N\beta\Delta f})$ for $\Delta f \ne 0$, and $p_{\mathrm{fix}}(0) = 1/N$.

From every genotype the [expected number of steps](../../../Probability/markov-chains/foster-lyapunov-criteria/expected-hitting-time.md) until the population reaches the all-ones genotype, the peak of the landscape, is at most

$$\frac{n^2}{(1 - 3e^{-2})\,p_{\mathrm{fix}}(1)}, \qquad 1 - 3e^{-2} \approx 0.594.$$

The condition $\beta \ge 1/2$ is the same for every $n$. The source states the bound up to a constant factor, as $O\big(n^2/p_{\mathrm{fix}}(1)\big)$.

## Related topics

- [Logarithmic selection threshold for adaptation on additive landscapes](logarithmic-selection-threshold-for-adaptation-on-additive-landscapes.md): the additive case, which needs selection strength growing logarithmically in the number of sites.

## Sources

- J. P. Heredia, B. Trubenová, D. Sudholt, T. Paixão, "Selection limits to adaptive walks on correlated landscapes", Genetics 205:803–825 (2017), Eqs (1)–(2) and (6)–(8), the ridge-function analysis with Fig 4, Appendix B (Lemmas 2–3) and Appendix F (Theorems 12–13), <https://doi.org/10.1534/genetics.116.189340>, PMCID PMC5289853.

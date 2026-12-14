# Polynomial adaptation time on unimodal landscapes

**Model.** Let $n$ be a nonnegative integer and $f:\{0,1\}^n\to\mathbb R$. A population of size $N$ in the weak-mutation regime has genotype $x$; when $n>0$ each trial mutates a uniformly random site and the mutant fixes with probability [$p_{\mathrm{fix}}(\Delta f)$](p-fix.md) $= (1 - e^{-2\beta\Delta f})/(1 - e^{-2N\beta\Delta f})$ (and $1/N$ when $N\beta\Delta f = 0$), which gives the [weak-mutation chain](weak-mutation-matrix.md) on genotypes. For $n=0$ there is only the empty genotype and the chain stays there. The function $f$ is [unimodal](is-unimodal.md) if every genotype below the maximum fitness has a one-mutation neighbour of strictly higher fitness.

**Theorem.** Let $f$ be unimodal, $N \ge 3$ and $\beta \ge 1/2$. Let $\delta>0$ be at most the absolute value of every nonzero single-site fitness change, let $d$ be at least every fitness difference $|f(x) - f(y)|$, and let $c > 1$ with $\ln[(1 + 1/\delta)\,c\,n] \le 2(N-1)\beta\delta$. Use the real-logarithm convention $\ln 0=0$ in the selection inequality when $n=0$. Then from every genotype the expected number of mutation trials for the weak-mutation chain to reach the set of maxima of $f$ is at most

$$\frac{c}{c-1}\cdot\frac{n\,d}{\delta\,p_{\mathrm{fix}}(\delta)}.$$

## Related topics

- [Logarithmic selection threshold for adaptation on additive landscapes](logarithmic-selection-threshold-for-adaptation-on-additive-landscapes.md): bounds on adaptation time above and below a logarithmic selection threshold in the additive setting.

## Sources

- J. P. Heredia, B. Trubenová, D. Sudholt, T. Paixão, "Selection limits to adaptive walks on correlated landscapes", Genetics 205:803–825 (2017), Eqs (1)–(2) and (6)–(8), Appendix B (Lemmas 2–3) and Appendix F (Theorem 12), <https://doi.org/10.1534/genetics.116.189340>, PMCID PMC5289853. The source states the bound as $T_{\mathrm{unimodal}} \le O[n/p_{\mathrm{fix}}(\delta) \cdot d/\delta]$ (Eq. (8)); the explicit constant $c/(c-1)$ is derived here.

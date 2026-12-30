# Closed form of the weak-mutation fixation probability

Let $N \ge 1$ be an integer population size, and let the selection strength $\beta$ and the fitness difference $\Delta f$ be real numbers with $\beta\,\Delta f \ne 0$. The [fixation probability in the weak-mutation regime](p-fix.md) is

$$p_{\mathrm{fix}}(\Delta f) = \frac{1 - e^{-2\beta\Delta f}}{1 - e^{-2N\beta\Delta f}}.$$

It is [Kimura's fixation probability](../../population-genetics/diffusion-theory/construction-and-markov-properties-of-wright-fisher/wright-fisher-diffusion/kimura-fixation.md) $u_\sigma(x)$ with $\sigma = N\beta\,\Delta f$ for a mutant at initial frequency $x = 1/N$. For $\beta\,\Delta f = 0$ the quotient would read $0/0$; there $p_{\mathrm{fix}}(\Delta f) = 1/N$ by definition.

## Sources

- J. P. Heredia, B. Trubenová, D. Sudholt, T. Paixão, "Selection limits to adaptive walks on correlated landscapes", Genetics 205:803–825 (2017), Eqs (1)–(2) and (6)–(8), the ridge-function analysis with Fig 4, Appendix B (Lemmas 2–3) and Appendix F (Theorems 12–13), <https://doi.org/10.1534/genetics.116.189340>, PMCID PMC5289853.

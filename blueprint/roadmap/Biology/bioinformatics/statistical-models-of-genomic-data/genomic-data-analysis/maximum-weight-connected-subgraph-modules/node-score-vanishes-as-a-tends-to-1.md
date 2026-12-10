# Node score vanishes as a tends to 1

This page asks how the adjusted log-likelihood-ratio node score behaves when the fitted signal component of the beta-uniform mixture becomes indistinguishable from the uniform noise, that is, when the data carry no detectable signal.

**Setting.** Aggregated p-values $x \in (0, 1]$ are modelled by the beta-uniform mixture $f(x \mid \lambda, a) = \lambda + (1 - \lambda)\, a\, x^{a - 1}$, with uniform noise weight $\lambda \in [0, 1]$ and a $\mathrm{Beta}(a, 1)$ signal component of density $a x^{a-1}$ and shape parameter $a$. For a significance threshold $\tau \in (0, 1)$, the node score is $S(x) = (a - 1)\big(\log x - \log \tau\big)$, the log-likelihood ratio of signal to noise shifted to vanish at $\tau$.

**Proposition.** As $a \to 1$ the signal density tends to the uniform, and $S(x) \to 0$ for all $x$: with no detectable signal, even very small p-values score zero (in the source, fitting purely random p-values gave $\lambda = 1$, $a = 1$ and all-zero scores).

## Sources

- M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar, T. Müller, "Identifying functional modules in protein–protein interaction networks: an integrated exact approach", Bioinformatics (2008), Section 3.1.2 and Section 5, <https://doi.org/10.1093/bioinformatics/btn161> (PMC2718639).

# Adjusted log-likelihood-ratio node score

This page defines the additive score given to each node of a protein–protein interaction network from its aggregated p-value, built from the signal and noise components of a fitted beta-uniform mixture and a significance threshold.

**Setting.** A node has aggregated p-value $x \in (0, 1]$. The aggregated p-values are modelled by the beta-uniform mixture $f(x \mid \lambda, a) = \lambda + (1 - \lambda)\, a\, x^{a - 1}$: a uniform noise component (density $1$) with weight $\lambda \in [0, 1]$ and a $\mathrm{Beta}(a, 1)$ signal component with density $a x^{a-1}$ and fitted shape parameter $0 < a < 1$. The number $\tau \in (0, 1)$ is a significance threshold, and $\log$ is the natural logarithm.

**Definition.** The log-likelihood ratio of signal to noise at $x$ is $\log(a x^{a-1}/1)$; shifting it to vanish at a significance threshold $\tau$ gives the additive node score

$$S(x) = \log\frac{a x^{a - 1}}{a \tau^{a - 1}} = (a - 1)\big(\log x - \log \tau\big),$$

which is positive exactly when $x < \tau$ (because $a < 1$) and negative for $x > \tau$.

As detailed in Pounds and Morris (2003), the mixture model allows the estimation of the false discovery rate (FDR); from it the source calculates a threshold $P$-value $\tau(\mathrm{FDR})$, which controls the FDR for the positively scoring $P$-values.

## Expansion

The source prints neither the FDR estimate nor a closed form for $\tau(\mathrm{FDR})$; it defers both to Pounds and Morris (2003). The score is a likelihood ratio test statistic shifted by the constant $(a - 1)\log\tau$, so adjusted and unadjusted scores differ by an additive offset, and the single parameter FDR controls module size.

## Sources

- M. T. Dittrich, G. W. Klau, A. Rosenwald, T. Dandekar, T. Müller, "Identifying functional modules in protein–protein interaction networks: an integrated exact approach", Bioinformatics (2008), Section 3.1.2, Eq. (3), <https://doi.org/10.1093/bioinformatics/btn161> (PMC2718639).

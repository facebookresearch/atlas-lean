# Geometric intergap lengths under the neutral indel model

Let $X_0, X_1, \dots$ be independent indicators on a probability space, where $X_n = 1$ means an indel at aligned site $n$, each with the same indel probability $\Pr(X_n = 1) = \rho$, where $0 < \rho \le 1$, and let $C > 0$. For a starting site $s$ let $L_s$ be the [intergap length](intergap-length.md): the number of homologous sites before the first indel at or after $s$. Then:

1. almost surely there is an indel at or after every starting site $s$;
2. $L_s$ is geometric for every $s$: $\Pr(L_s = \ell) = \rho\,(1 - \rho)^{\ell}$ for $\ell = 0, 1, 2, \dots$, and $L_{n+1}$ has the same law conditional on an indel at site $n$;
3. $L_s$ and $L_s + 1$ are integrable, with $\mathbb E\,L_s = (1 - \rho)/\rho$ and $\mathbb E(L_s + 1) = 1/\rho$;
4. the [neutral histogram](neutral-histogram.md) $C (1 - \rho)^{\ell}$ equals $(C/\rho)\Pr(L_s = \ell)$, and for $\rho < 1$ it is positive with $\log\bigl(C(1 - \rho)^{\ell}\bigr) = \log C + \ell \log(1 - \rho)$;
5. for every histogram $H \ge 0$ with $\sum_{\ell} \ell H_\ell$ summable and positive, and every cutoff $\ell_{\min}$, the [length-weighted excess](weighted-excess.md) is summable and the [ungapped mass](ungapped-mass.md) equals $\sum_{\ell} \ell H_\ell > 0$;
6. for $\rho < 1$ the neutral histogram has positive ungapped mass and [excess](intergap-excess.md) $\sigma = 0$ at every cutoff;
7. every finite mixture $f(\ell) = \sum_i w_i r_i (1 - r_i)^{\ell}$ with weights $w_i \ge 0$, not all zero, and rates $0 < r_i < 1$ is log-convex: $f(\ell + 1)^2 \le f(\ell)\, f(\ell + 2)$.

An immediate indel has length zero and distance one. At the endpoint $\rho=1$ this happens almost surely, so the two means are zero and one; the log-linear statement is only for $\rho<1$.

## Remarks

The source's claims beyond the statement above. The Neutral Indel Model: "Note that this conclusion holds irrespective of the distribution of indel lengths themselves, and of the relative incidence of insertions and deletions." Accounting for Indel Rate Variation: "Neutral indel rate variation would cause the IGS-length distributions under neutrality to be a mixture of geometrics." and "Note that σ is not an estimate of the proportion of nucleotides under selection, although it does provide a rough upper bound."

## Sources

- Lunter G, Ponting CP, Hein J, "Genome-wide identification of human functional DNA using a neutral indel model" (2006), Results, "The Neutral Indel Model" and "Accounting for Indel Rate Variation", and Materials and Methods, "Intergap length histograms", <https://doi.org/10.1371/journal.pcbi.0020005>, PMCID PMC1326222.

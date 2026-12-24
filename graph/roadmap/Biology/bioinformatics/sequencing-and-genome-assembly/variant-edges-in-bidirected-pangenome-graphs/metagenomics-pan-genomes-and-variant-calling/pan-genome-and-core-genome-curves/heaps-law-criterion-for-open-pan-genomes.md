# Heaps-law criterion for open pan-genomes

Consider an infinite random sequence of genomes of a species. Each genome contains a finite set of gene families, but the sets need not all lie in one finite family set. Let $P(k)$ be the expected [pan-genome size](pan-and-core-genome-size-curves.md) of the first $k$ genomes, counting each distinct family once. In particular $P(0)=0$. Call the pan-genome **closed** if the sequence $P$ is bounded and **open** otherwise.

Suppose the expected number of new families contributed by genome $k$ follows the exact power law

$$
\Delta(k) = P(k)-P(k-1) = \kappa k^{-\alpha},\qquad k\ge 1,\quad \kappa > 0,\quad \alpha\in\mathbb R.
$$

1. The pan-genome is closed if and only if $\alpha > 1$, in which case $P(k)$ converges to a finite limit.
2. If $\alpha < 1$, then $P(k) \sim \frac{\kappa}{1-\alpha}\, k^{1-\alpha}$, a power law with positive exponent $\gamma = 1 - \alpha$. If $\alpha = 1$, then $P(k) \sim \kappa \ln k$. Here $\sim$ means the ratio tends to one as $k\to\infty$.

## Remarks

The source's claims beyond the statement above.

A fit $P(k) \approx A k^{\gamma} + C$ with $A>0$ and $\gamma>0$ indicates an open pan-genome, while a curve approaching a plateau indicates a closed one. This interpretation depends on extrapolation, not just the observed sample (Chaudhari, Gupta and Dutta, Methods, “Pan-genome profile analysis”, and Results, “Pan-genome profile estimation and statistics”) (not read; unverified).

## Sources

- N. M. Chaudhari, V. K. Gupta and C. Dutta, "BPGA: an ultra-fast pan-genome analysis pipeline", Scientific Reports 6 (2016) 24373, Methods ("Pan-genome profile analysis": power-law fit to the pan-genome curve, exponential fit to the core-genome curve) and Results ("Pan-genome profile estimation and statistics"), <https://doi.org/10.1038/srep24373>, PMCID PMC4829868.
- H. Tettelin, D. Riley, C. Cattuto and D. Medini, "Comparative genomics: the bacterial pan-genome", Current Opinion in Microbiology 11 (2008) 472–477 (Heaps' law formulation of open and closed pan-genomes).

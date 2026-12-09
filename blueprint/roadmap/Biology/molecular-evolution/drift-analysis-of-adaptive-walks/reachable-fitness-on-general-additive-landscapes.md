# Reachable fitness on general additive landscapes

This page asks what fitness level a monomorphic population in the weak-mutation regime reaches quickly on an additive landscape whose sites carry arbitrary positive weights, at a given population size and selection strength.

**Model.** A monomorphic population of size $N$ has genotype $x \in \{0,1\}^n$. Each step a uniformly random site is mutated, and the mutant replaces the resident with Kimura's fixation probability

$$p_{\mathrm{fix}}(\Delta f) = \frac{1 - e^{-2\beta\Delta f}}{1 - e^{-2N\beta\Delta f}},$$

where $\Delta f$ is the fitness difference and $\beta > 0$ the selection strength; time is counted in mutation trials. The general additive landscape is $f_{\mathrm{add}}(x) = \sum_i w_i x_i$ with weights $w_i > 0$ and $\sum_i w_i = W$, the peak fitness. Here $c > 1$ is a constant, $w^*$ is a critical weight separating the large-effect sites (weight above $w^*$) from the small-effect ones, $n^*$ counts the small-effect sites, and $p_{\mathrm{fix}}(w^*)$ is the fixation probability of a mutation that raises fitness by $w^*$. Fitness at least $W - n^*w^*$ is reached when the resident's $f_{\mathrm{add}}$ value is at least $W - n^*w^*$. $O(n)$ stands for a term at most a constant times $n$.

**Theorem.** With a critical weight $w^* > \ln(cn)/[2(N-1)\beta]$ and $n^*$ the number of sites with $w_i \le w^*$, fitness at least $W - n^*w^*$ is reached in expected time $(n\ln n + O(n))/p_{\mathrm{fix}}(w^*)$.

## Depends on

- [Closed form of Kimura's fixation probability](../../population-genetics/moran-model/kimura-fixation-half.md)

## Proof depends on

- [Fast adaptation on equal effects above threshold](fast-adaptation-on-equal-effects-above-threshold.md)

## Expansion

For general weights the large-effect sites behave like the equal-effects case.

## Sources

- J. P. Heredia, B. Trubenová, D. Sudholt, T. Paixão, "Selection limits to adaptive walks on correlated landscapes", Genetics 205:803–825 (2017), Results, general additive landscapes, and Appendix E (Eq E2), <https://doi.org/10.1534/genetics.116.189340>, PMCID PMC5289853.

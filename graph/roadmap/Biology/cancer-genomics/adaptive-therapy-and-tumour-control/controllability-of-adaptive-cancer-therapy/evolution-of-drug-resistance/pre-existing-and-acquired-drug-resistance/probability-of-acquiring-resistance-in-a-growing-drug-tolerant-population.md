# Probability of acquiring resistance in a growing drug-tolerant population

**Model.** A population of $N_0$ drug-tolerant cells evolves as a linear birth–death process with birth rate $b$ and death rate $d$, $b > d \ge 0$, so its expected size is $N_0 e^{(b-d)t}$. At each birth, independently, a daughter acquires a specific resistance mutation with probability $\mu \in (0,1)$.

**Birth count.** The number of birth events from time $0$ to time $T \ge 0$ is estimated by

$$B(T) = \frac{b\,N_0\,e^{(b-d)T}}{b-d}.$$

**Acquisition probability.** Treating the number of births as fixed at $B(T)$, the probability that at least one resistance mutation has arisen by time $T$ is

$$R(T) = 1 - (1-\mu)^{B(T)} \;\approx\; \mu\,B(T) \quad \text{when } \mu B(T) \ll 1.$$

## Remarks

Hata, Niederst, Archibald et al. (Online Methods, "Mathematical modeling of evolution of T790M from drug tolerant cells") write $R = 1-(1-\mu)^{N_0 e^{(b-d)T} b/(b-d)} \sim N_0 e^{(b-d)T}\frac{b}{b-d}\,\mu$ with no condition, where $R$ is "the fraction of PC9 drug tolerant pools that acquire a T790M mutation as a function of time ($T$)", and $N_0 e^{(b-d)T} b/(b-d)$ is "the number of birth events from day 0 to the end of the experiment". They add that "the mutation rate in the equation is not the average mutation per SNV per cell division, but rather 360 times larger". The approximation fails when $\mu B(T)$ is not small, see the Expansion; the statement keeps it for $\mu B(T) \ll 1$.

## Expansion

Each birth is an independent Bernoulli($\mu$) trial for the mutation, so the chance of no mutation in $B$ births is $(1-\mu)^B$, and fixing the number of births at $B(T)$ gives $R(T)$. The rate $\mu$ is the effective rate for the specific resistance allele: for EGFR T790M in a cell line with about ten EGFR copies and a CpG-deamination hotspot it was taken about 360 times the average per-site rate. With $N_0 = 150$ tolerant cells, $b = 0.0162$ and $d = 0.015$ per hour (so $b - d = 0.0012$ per hour; the measured average growth rate of the tolerant pools was $0.0015 \pm 0.0012$ per hour), the approximation agreed with Monte Carlo simulations of the branching process, $10{,}000$ runs per set of values, and showed that slowly dividing drug-tolerant cells can acquire T790M within months.

The following is derived here, not stated in the source.

- **Where the birth count comes from.** Births occur at rate $b\,N(t)$, whose mean is $b N_0 e^{(b-d)t}$, so the expected number of births on $[0,T]$ is $\int_0^T b N_0 e^{(b-d)t}\,dt = B(T)\bigl(1 - e^{-(b-d)T}\bigr)$, of which $B(T)$ is the form for $(b-d)T \gg 1$.
- **The approximation.** Since $e^{(b-d)T} \ge 1$ and $b/(b-d) \ge 1$, $B(T) \ge N_0$, so $B(T) \ge 1$ unless $N_0 = 0$, when $R(T) = \mu B(T) = 0$. With $x = -B\ln(1-\mu) \ge \mu B$, $R = 1 - e^{-x}$ satisfies $x/(1+x) \le R$; Bernoulli's inequality, $(1-\mu)^B \ge 1 - \mu B$ for $B \ge 1$, gives $R \le \mu B$. So $\mu B/(1+\mu B) \le R(T) \le \mu B(T)$, and $R(T)/(\mu B(T)) \to 1$ as $\mu B(T) \to 0$.
- **Without $\mu B(T)$ small** the approximation fails: for $\mu = 1/2$ and $B(T) \ge 4$, $R(T) < 1 < 2 \le \mu B(T)$.
- **Establishment.** $R(T)$ bounds the probability that a resistant lineage founded by time $T$ is established, since such a lineage needs a mutation by time $T$. In the source's model the cells "upon birth, mutate at a rate $\mu$" (Online Methods), each birth with its own mark. For a random number $K$ of births, independent of these marks, with $\mathbb E K \le B(T)$, the probability of at least one mutation among them is $1 - \mathbb E(1-\mu)^K \le 1 - (1-\mu)^{\mathbb E K} \le R(T)$, by Jensen's inequality for the convex function $s \mapsto (1-\mu)^s$. The independence is needed: for $K$ the index of the first mutated birth, of mean $1/\mu$, a mutation among the first $K$ births is certain, which exceeds $R(T)$ although $\mathbb E K = 1/\mu \le B(T)$ whenever $1/\mu \le B(T)$.

Statement prerequisites:

- [Mean population size of the linear birth–death process](../../../../../../Probability/branching-processes/linear-birth-death-process/has-sum-mul-prob.md)

## Sources

- A. N. Hata, M. J. Niederst, H. L. Archibald et al., "Tumor cells can follow distinct evolutionary paths to become resistant to epidermal growth factor receptor inhibition", Nature Medicine 22 (2016), 262–269, Online Methods ("Mathematical modeling of evolution of T790M from drug tolerant cells": the model, the growth-rate estimate, the effective mutation rate, the analytical approximation and the comparison with Monte Carlo simulations, Supplementary Fig. 9), <https://doi.org/10.1038/nm.4040>; read in the author manuscript, PMC4900892.

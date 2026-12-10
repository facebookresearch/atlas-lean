# Factorial moments of the cultural trait count

In a cultural-evolution model where traits are invented, learned and lost at death, this page concerns the factorial moments of the number of distinct traits a sample carries at stationarity. It relates those moments to the total length of the sample's ancestral learning graph.

**Model.** A population of fixed size $N$ evolves in continuous time. Each individual dies at rate $u$ and is replaced by a newborn with no traits; at rate $s$ it learns from a uniformly chosen cultural parent (possibly itself) and adds all of the parent's traits to its own; and at rate $\mu$ it invents a new trait. Tracing backward from a sample of $n$ individuals, the set of lineages from which the sample could have learned forms the *ancestral learning graph* (ALG). Its number of lines $Y(\tau)$ at backward time $\tau$ is the stochastic logistic birth–death chain on $\{0, \dots, N\}$ with $Y(0) = n$, absorbed at $0$, with rates
$$\lambda_y = s\,y\,\frac{N-y}{N} \quad(\text{branching by learning}), \qquad \mu_y = u\,y \quad(\text{loss by death}).$$
Let $L_n = \int_0^\infty Y(\tau)\,d\tau$ be the total length of the genealogy and $C_n$ the number of traits of the sample (in stationarity), that is, the number of distinct traits carried by at least one of the $n$ sampled individuals. For $m \ge 1$, $(C_n)_m = C_n(C_n-1)\cdots(C_n-m+1)$ is the falling factorial.

**Theorem.** For every $m \ge 1$, the factorial moments of $C_n$ are $\mathbb{E}[(C_n)_m] = \mu^m\,\mathbb{E}[L_n^m]$.

## Depends on

- [Sis Rate Matrix](../../../epidemiology/stochastic-epidemic-models/extinction-times-in-the-stochastic-sis-logistic/sis-rate-matrix.md)
- [Mixed Poisson law of the cultural trait count](mixed-poisson-law-of-the-cultural-trait-count.md)

## Proof depends on

- [Mixed Poisson law of the cultural trait count](mixed-poisson-law-of-the-cultural-trait-count.md)

## Proof idea

The mixed Poisson law reduces trait statistics to the path integral $L_n$.

## Sources

- J. Y. Wakano, H. Ohtsuki, Y. Kobayashi and E. Baake, "Evolving genealogies in cultural evolution, the descendant process, and the number of cultural traits", Theoretical Population Biology 168 (2026), 1–18, <https://doi.org/10.1016/j.tpb.2025.12.003>. Numbering as in the preprint arXiv:2505.08677v2, <https://arxiv.org/abs/2505.08677v2>: Section 3.1, subsection "Moments of $C_n$" (factorial moments of $C_n$).

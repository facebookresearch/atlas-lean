# Mixed Poisson law of the cultural trait count

In a cultural-evolution model where traits are invented, learned and lost at death, this page concerns the number of distinct traits a sample carries at stationarity. It asks how the law of that number relates to the total length of the sample's ancestral learning graph.

**Model.** A population of fixed size $N$ evolves in continuous time. Each individual dies at rate $u$ and is replaced by a newborn with no traits; at rate $s$ it learns from a uniformly chosen cultural parent (possibly itself) and adds all of the parent's traits to its own; and at rate $\mu$ it invents a new trait. Tracing backward from a sample of $n$ individuals, the set of lineages from which the sample could have learned forms the *ancestral learning graph* (ALG), the cultural analogue of the ancestral selection graph. Its number of lines $Y(\tau)$ at backward time $\tau$ is the stochastic logistic birth–death chain on $\{0, \dots, N\}$ with $Y(0) = n$, absorbed at $0$, with rates
$$\lambda_y = s\,y\,\frac{N-y}{N} \quad(\text{branching by learning}), \qquad \mu_y = u\,y \quad(\text{loss by death}).$$
Let $L_n = \int_0^\infty Y(\tau)\,d\tau$ be the total length of the genealogy and $C_n$ the number of traits of the sample (in stationarity), that is, the number of distinct traits carried by at least one of the $n$ sampled individuals. $\operatorname{Poi}(\nu)$ denotes the Poisson distribution with mean $\nu$.

**Theorem.** Since innovations fall as a Poisson process of rate $\mu$ on the lines of the ALG, conditionally on the genealogy $C_n \sim \operatorname{Poi}(\mu L_n)$.

## Depends on

- [Sis Rate Matrix](../../../epidemiology/stochastic-epidemic-models/extinction-times-in-the-stochastic-sis-logistic/sis-rate-matrix.md)

## Proof depends on

None.

## Proof idea

The sample's trait set is exactly the set of innovations falling on the ALG, which gives the mixed Poisson law.

## Sources

- J. Y. Wakano, H. Ohtsuki, Y. Kobayashi and E. Baake, "Evolving genealogies in cultural evolution, the descendant process, and the number of cultural traits", Theoretical Population Biology 168 (2026), 1–18, <https://doi.org/10.1016/j.tpb.2025.12.003>. Numbering as in the preprint arXiv:2505.08677v2, <https://arxiv.org/abs/2505.08677v2>: Section 3 (Eq. (15)).

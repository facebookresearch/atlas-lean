# Symmetric and asymmetric stem-cell division branching model

In the Clayton–Klein–Simons stochastic stem-cell lineage model, each stem cell divides independently at rate $\lambda > 0$ into two stem cells (probability $r$), one stem and one committed cell (probability $1 - 2r$), or two committed cells (probability $r$); the two symmetric outcomes are equally likely, which keeps the tissue in homeostasis.

**Definition.** Fix a division rate $\lambda > 0$ and a symmetric-division probability $r$ with $0 < r \le 1/2$. Let $N(t) \in \mathbb{N}$ denote the number of stem cells in a clone at time $t \ge 0$.

1. **Continuous-time Markov branching dynamics:** Each stem cell independently waits an exponential time with rate $\lambda$ and divides into:
   - two stem cells ($S \to S + S$, net change $+1$) with probability $r$;
   - one stem cell and one committed progenitor ($S \to S + C$, net change $0$) with probability $1 - 2r$;
   - two committed progenitors ($S \to C + C$, net change $-1$) with probability $r$.

Equivalently, $N(t)$ is a linear continuous-time birth–death process on $\mathbb{N}$ with equal birth and death rates $b_n = d_n = r\lambda n$, absorbed at $n = 0$.

2. **Population homeostasis (criticality):** Because the two symmetric outcomes are equally likely, the process is critical: the expected stem-cell count $\mathbb{E}[N(t)]$ stays equal to $N(0)$ despite stochastic fate choices at the single-cell level.

## Depends on

- [Kendall's law of the linear birth–death process](../../../../../Probability/branching-processes/linear-birth-death-process/prob.md)
- [Mean population size of the linear birth–death process](../../../../../Probability/branching-processes/linear-birth-death-process/has-sum-mul-prob.md)

## Proof depends on

None.

## Related topics

- [Stem cell division model](stem-cell-division-model.md), the formal model with general probabilities $r_+$ and $r_-$ of the two symmetric outcomes, which the sources do not treat.

## Sources

- E. Clayton, D. P. Doupé, A. M. Klein, D. J. Winton, B. D. Simons, and P. H. Jones, "A single type of progenitor cell maintains normal epidermis", *Nature* 446 (2007), 185–189, Supplementary Information, single-proliferative compartment model, Eq. (5). <https://doi.org/10.1038/nature05574>
- A. M. Klein and B. D. Simons, "Universal patterns of stem cell fate in cycling adult tissues", *Development* 138(15) (2011), 3103–3111, Box 2 (cell-autonomous self-renewal). <https://doi.org/10.1242/dev.060103>

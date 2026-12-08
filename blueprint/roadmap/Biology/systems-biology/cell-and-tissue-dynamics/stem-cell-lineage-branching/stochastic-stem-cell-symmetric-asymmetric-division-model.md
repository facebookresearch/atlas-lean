# Symmetric and asymmetric stem-cell division branching model

In the Clayton–Klein–Simons stochastic stem-cell lineage model, each stem cell divides independently at rate $\lambda > 0$ into two stem cells (probability $r_+$), one stem and one committed cell (probability $1 - r_+ - r_-$), or two committed cells (probability $r_-$); tissue homeostasis corresponds to the critical balance $r_+ = r_-$.

**Definition.** Fix division rate $\lambda > 0$ and division-outcome probabilities $r_+, r_- \ge 0$ with $r_+ + r_- \le 1$. Let $N(t) \in \mathbb{N}$ denote the number of stem cells in a clone at time $t \ge 0$.

1. **Continuous-time Markov branching dynamics:** Each stem cell independently waits an exponential time with rate $\lambda$ and divides into:
   - two stem cells ($S \to S + S$, net change $+1$) with probability $r_+$;
   - one stem cell and one committed progenitor ($S \to S + C$, net change $0$) with probability $1 - r_+ - r_-$;
   - two committed progenitors ($S \to C + C$, net change $-1$) with probability $r_-$.

Equivalently, $N(t)$ is a linear continuous-time birth–death process on $\mathbb{N}$ with birth rate $b_n = r_+ \lambda n$ and death rate $d_n = r_- \lambda n$ absorbed at $n = 0$.

2. **Population homeostasis (criticality):** The model is **homeostatic (critical)** when $r_+ = r_- = r > 0$, so that the expected stem-cell count $\mathbb{E}[N(t)] = N(0) e^{(r_+ - r_-)\lambda t}$ remains constant in time despite stochastic fate choices at the single-cell level.

## Depends on

- [Kendall's law of the linear birth–death process](../../../../Probability/branching-processes/linear-birth-death-process/prob.md)
- [Mean population size of the linear birth–death process](../../../../Probability/branching-processes/linear-birth-death-process/has-sum-mul-prob.md)

## Proof depends on

None.

## Sources

- E. Clayton, D. P. Doupé, A. M. Klein, D. J. Winton, B. D. Simons, and P. H. Jones, "A single type of progenitor cell maintains normal epidermis", *Nature* 446 (2007), 185–189, Supplementary Information. <https://doi.org/10.1038/nature05574>
- A. M. Klein and B. D. Simons, "Universal patterns of stem cell fate in cycling adult tissues", *Development* 138(15) (2011), 3103–3111, Box 1. <https://doi.org/10.1242/dev.060103>

# Sojourn times of the ALG line count

In a cultural-evolution model with a fixed population size, this page concerns the chain that counts the lines of a sample's ancestral learning graph backward in time. It asks how long that chain is expected to spend in each state before it dies out, given the sample size it starts from.

**Model.** A population of fixed size $N$ evolves in continuous time. Each individual dies at rate $u$ and is replaced by a newborn with no traits; at rate $s$ it learns from a uniformly chosen cultural parent (possibly itself) and adds all of the parent's traits to its own; and at rate $\mu$ it invents a new trait. Tracing backward from a sample of $n$ individuals, the set of lineages from which the sample could have learned forms the *ancestral learning graph* (ALG), the cultural analogue of the ancestral selection graph. Its number of lines $Y(\tau)$ at backward time $\tau$ is the stochastic logistic birth–death chain on $\{0, \dots, N\}$ with $Y(0) = n$, absorbed at $0$, with rates
$$\lambda_y = s\,y\,\frac{N-y}{N} \quad(\text{branching by learning}), \qquad \mu_y = u\,y \quad(\text{loss by death}).$$

**Notation.** For $n, j \in \{1, \dots, N\}$, $\zeta_{nj}$ is the expected total time that the line-counting chain $Y$ spends in state $j$ before absorption at $0$ when $Y(0) = n$. The falling factorial is $(x)_k = x(x-1)\cdots(x-k+1)$ for $k \ge 1$, with $(x)_0 = 1$.

**Theorem.** For the ALG, for every $n, j \in \{1, \dots, N\}$,
$$\zeta_{nj} = \sum_{\ell=1}^{\min\{n,j\}}\frac{1}{uj}\Big(\frac{s}{Nu}\Big)^{j-\ell}(N-\ell)_{j-\ell},$$
with $(x)_k$ the falling factorial.

## Depends on

- [Sis Rate Matrix](../../../epidemiology/stochastic-epidemic-models/extinction-times-in-the-stochastic-sis-logistic/sis-rate-matrix.md)

## Proof depends on

- [Sis Rate Matrix](../../../epidemiology/stochastic-epidemic-models/extinction-times-in-the-stochastic-sis-logistic/sis-rate-matrix.md)
- [Expected sojourn times before absorption](expected-sojourn-times-before-absorption.md)

## Proof idea

Every learning arrow hitting a line of the backward graph adds the cultural parent as a potential ancestor, and a death removes a line because a newborn has no traits, so the ALG line count jumps $y \to y+1$ at rate $s y (N-y)/N$ and $y \to y-1$ at rate $u y$.

## Sources

- J. Y. Wakano, H. Ohtsuki, Y. Kobayashi and E. Baake, "Evolving genealogies in cultural evolution, the descendant process, and the number of cultural traits", Theoretical Population Biology 168 (2026), 1–18, <https://doi.org/10.1016/j.tpb.2025.12.003>. Numbering as in the preprint arXiv:2505.08677v2, <https://arxiv.org/abs/2505.08677v2>: Section 3.1 (expected sojourn times of the ALG line-counting chain).

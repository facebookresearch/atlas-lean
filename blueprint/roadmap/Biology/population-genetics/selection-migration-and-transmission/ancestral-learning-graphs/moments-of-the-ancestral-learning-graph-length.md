# Moments of the ancestral learning graph length

In a cultural-evolution model with a fixed population size, this page concerns the total length of the ancestral learning graph of a sample, meaning the total time its lines stay alive backward in time. It asks for the moments of this length in terms of the expected sojourn times of the graph's line count.

**Model.** A population of fixed size $N$ evolves in continuous time. Each individual dies at rate $u$ and is replaced by a newborn with no traits; at rate $s$ it learns from a uniformly chosen cultural parent (possibly itself) and adds all of the parent's traits to its own; and at rate $\mu$ it invents a new trait. Tracing backward from a sample of $n$ individuals, the set of lineages from which the sample could have learned forms the *ancestral learning graph* (ALG), the cultural analogue of the ancestral selection graph. Its number of lines $Y(\tau)$ at backward time $\tau$ is the stochastic logistic birth–death chain on $\{0, \dots, N\}$ with $Y(0) = n$, absorbed at $0$, with rates
$$\lambda_y = s\,y\,\frac{N-y}{N} \quad(\text{branching by learning}), \qquad \mu_y = u\,y \quad(\text{loss by death}).$$
Let $L_n = \int_0^\infty Y(\tau)\,d\tau$ be the total length of the genealogy.

**Notation.** For $i, j \in \{1, \dots, N\}$, $\zeta_{ij}$ is the expected total time that the line-counting chain spends in state $j$ before absorption at $0$ when started from $i$; it equals $\zeta_{ij} = \sum_{\ell=1}^{\min\{i,j\}}\frac{1}{uj}\big(\frac{s}{Nu}\big)^{j-\ell}(N-\ell)_{j-\ell}$, where $(x)_k = x(x-1)\cdots(x-k+1)$ for $k \ge 1$ and $(x)_0 = 1$. Sums over $j, j_1, \dots, j_m$ run over $\{1, \dots, N\}$.

**Theorem.** For the ALG and every $m \ge 1$, $\mathbb{E}[L_n^m] = m!\sum_{j_1,\dots,j_m}\zeta_{nj_1}\zeta_{j_1j_2}\cdots\zeta_{j_{m-1}j_m}\,j_1\cdots j_m$ (in particular $\mathbb{E}L_n = \sum_j j\,\zeta_{nj}$).

## Depends on

- [Sis Rate Matrix](../../../epidemiology/stochastic-epidemic-models/extinction-times-in-the-stochastic-sis-logistic/sis-rate-matrix.md)
- [Sojourn times of the ALG line count](sojourn-times-of-the-alg-line-count.md)

## Proof depends on

- [Sojourn times of the ALG line count](sojourn-times-of-the-alg-line-count.md)
- [Moments of path integrals of a birth-death chain](moments-of-path-integrals-of-a-birth-death-chain.md)

## Proof idea

The moment formula follows from the strong Markov property: the $m$-th moment of an additive functional is obtained by ordering the $m$ visit times and using expected sojourn times between successive visited states.

## Sources

- J. Y. Wakano, H. Ohtsuki, Y. Kobayashi and E. Baake, "Evolving genealogies in cultural evolution, the descendant process, and the number of cultural traits", Theoretical Population Biology 168 (2026), 1–18, <https://doi.org/10.1016/j.tpb.2025.12.003>. Numbering as in the preprint arXiv:2505.08677v2, <https://arxiv.org/abs/2505.08677v2>: Section 3.1 (moments of the length of the genealogy).

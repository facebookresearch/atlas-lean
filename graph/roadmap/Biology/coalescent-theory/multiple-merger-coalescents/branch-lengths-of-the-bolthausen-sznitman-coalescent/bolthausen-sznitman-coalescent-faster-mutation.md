# Bolthausen-Sznitman coalescent in the faster-mutation regime

Open problem: decide whether the genealogy of a sample from Schweinsberg's Moran model with beneficial mutations still converges to the Bolthausen–Sznitman coalescent when the mutation rate is fast enough that his assumption (A2) fails while (A1) and (A3) hold; Schweinsberg calls understanding the faster-mutation regime an important question for future work.

**Model.** Fix $N\ge2$, a beneficial mutation rate $\mu_N>0$ and a selective advantage $s_N>\mu_N$. A population of exactly $N$ individuals evolves in continuous time; each individual acquires mutations at the times of an independent Poisson process of rate $\mu_N$, offspring inherit their parent's mutations, and an individual with $j$ mutations has fitness $\max\{0,1+s_N(j-M(t))\}$, where $M(t)$ is the mean number of mutations in the population. Each individual dies at rate $1$ and is replaced by the offspring of an individual chosen with probability proportional to fitness. At time $0$ no individual carries a mutation. Put

$$k_N=\frac{\log N}{\log(s_N/\mu_N)},\qquad a_N=\frac{\log(s_N/\mu_N)}{s_N}.$$

The assumptions are (A1) $k_N/\log(1/s_N)\to\infty$, (A2) $k_N\log k_N/\log(s_N/\mu_N)\to0$ and (A3) $s_Nk_N\to0$.

**Genealogy.** For fixed $n\ge2$ and $T>0$, sample $n$ individuals at random at time $a_NT$, and for $u\ge0$ let $\Pi_N(u)$ be the partition of $\{1,\dots,n\}$ in which $i$ and $j$ share a block when the $i$-th and $j$-th sampled individuals have a common ancestor at time $a_N(T-u)$. Under (A1)-(A3) and $T>t+2$, Schweinsberg proved that $P(\Pi_N(1)\text{ is the partition into singletons})\to1$ and that the finite-dimensional distributions of $(\Pi_N(1+u))_{0\le u\le t}$ converge to those of the Bolthausen–Sznitman coalescent, the $\Lambda$-coalescent with $\Lambda$ the uniform law on $[0,1]$.

**Question.** For time scales $\tilde a_N>0$ and $T>0$, sample $n$ individuals at random at time $\tilde a_NT$ and let $\tilde\Pi_N(u)$ be the partition of $\{1,\dots,n\}$ in which $i$ and $j$ share a block when the $i$-th and $j$-th sampled individuals have a common ancestor at time $\tilde a_N(T-u)$. Decide whether, for every parameter sequence satisfying (A1) and (A3) but not (A2), there exist $\tilde a_N>0$, $c\ge0$ and $T_0\ge0$ such that for every $t>0$ and every $T>T_0+c+t$ the finite-dimensional distributions of $(\tilde\Pi_N(c+u))_{0\le u\le t}$ converge to those of the Bolthausen–Sznitman coalescent.

## What would settle it

- A proof, for every such parameter sequence, of explicit $\tilde a_N$, $c$ and $T_0$ such that for every $t>0$ and $T>T_0+c+t$ the finite-dimensional distributions of $(\tilde\Pi_N(c+u))_{0\le u\le t}$ converge to those of the Bolthausen–Sznitman coalescent; or
- a parameter sequence satisfying (A1) and (A3) but not (A2) for which no choice of $\tilde a_N$, $c$ and $T_0$ gives this convergence, for example because the rescaled genealogy converges to a different exchangeable coalescent.

## Status

Status (as of 2026-12-12): Open problem as posed by Schweinsberg (2017, §2 of arXiv:1507.00394v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

In §2 the source states that assumption (A2) "ensures that mutations do not happen too fast" for its analysis to be valid and that "understanding how the population evolves under faster mutation rates is an important question for future work"; its Theorem 2.1 is the convergence result above under (A1)-(A3). Desai, Walczak and Fisher (2013) and Neher and Hallatschek (2013) predicted Bolthausen–Sznitman genealogies for rapidly adapting populations, and Brunet, Derrida, Mueller and Munier (2007) proposed that such genealogies hold for a broad class of models of noisy traveling waves.

## Depends on

- [Merger rates of the Bolthausen–Sznitman coalescent](../../coalescents/merger-rate-volume.md)

## Proof depends on

None.

## Expansion

A formal statement defines the Moran model with beneficial mutations and the fitness function above, the scales $k_N$ and $a_N$, the assumptions (A1)-(A3), the ancestral partition process of a sample of size $n$, and the Bolthausen–Sznitman coalescent on partitions of $\{1,\dots,n\}$ by its merger rates. It states the proposition that for every parameter sequence satisfying (A1) and (A3) and violating (A2) there exist $\tilde a_N$, $c\ge0$ and $T_0\ge0$ such that for every $t>0$ and $T>T_0+c+t$ the finite-dimensional distributions of $(\tilde\Pi_N(c+u))_{0\le u\le t}$, for a sample taken at time $\tilde a_NT$, converge to those of the Bolthausen–Sznitman coalescent.

## Sources

- Jason Schweinsberg, "Rigorous results for a population model with selection II: genealogy of the population", *Electronic Journal of Probability* 22 (2017), paper 38, 1–54. <https://doi.org/10.1214/17-EJP58>; locators §2 (assumptions (A1)-(A3) and Theorem 2.1) follow the preprint arXiv:1507.00394v1, <https://arxiv.org/abs/1507.00394v1>
- Michael M. Desai, Aleksandra M. Walczak and Daniel S. Fisher, "Genetic diversity and the structure of genealogies in rapidly adapting populations", *Genetics* 193 (2013), 565–585. <https://doi.org/10.1534/genetics.112.147157>
- Richard A. Neher and Oskar Hallatschek, "Genealogies of rapidly adapting populations", *Proceedings of the National Academy of Sciences* 110 (2013), 437–442. <https://doi.org/10.1073/pnas.1213113110>
- É. Brunet, B. Derrida, A. H. Mueller and S. Munier, "Effect of selection on ancestry: an exactly soluble case and its phenomenological generalization", *Physical Review E* 76 (2007), 041104. <https://doi.org/10.1103/PhysRevE.76.041104>

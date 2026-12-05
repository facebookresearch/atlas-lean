# Fixation probabilities in the neutral K-allele diffusion

Let $K \ge 2$, $x \in \Delta_{K-1}$, and let $X = (X^1, \dots, X^K)$ be the neutral $K$-allele Wright–Fisher diffusion without mutation started at $x$: a process with continuous paths in the simplex $\Delta_{K-1}$ that solves the martingale problem, for test functions $C^2$ on a neighbourhood of the simplex, for the [generator](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator-on-the-simplex.md)

$$L = \frac12 \sum_{i,j=1}^K x_i(\delta_{ij} - x_j)\,\partial_i\partial_j$$

with $X_0 = x$, which [has a solution](../neutral-wright-fisher-martingale-problem/k-allele-realization-solves-the-k-allele-marting.md) and is [unique in law](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-k-allele-martingale-pr.md). Then almost surely $X$ eventually stays at a vertex of $\Delta_{K-1}$, so that one allele is fixed and every other is lost, and allele $i$ is the one fixed with probability equal to its initial frequency:

$$\mathbb{P}\bigl(\exists t_0 \ \forall t \ge t_0,\ X_t = e_i\bigr) = x_i \qquad (i = 1, \dots, K).$$

## Proof sketch

Pool all alleles but $i$: the frequency $X^i$ of allele $i$ against the rest is the neutral two-allele Wright–Fisher diffusion started at $x_i$, as $L$ applied to a function of $x_i$ alone is $\frac12 x_i(1 - x_i)\frac{d^2}{dx_i^2}$. So $X^i$ is [absorbed at $0$ or $1$ in finite time](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md) almost surely, and is [eventually $1$ with probability $x_i$](../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-fixation.md). Once every frequency is absorbed, the frequencies, which sum to $1$, are those of a vertex.

## Depends on

- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator-on-the-simplex.md)
- [The K-allele realization solves the K-allele martingale problem](../neutral-wright-fisher-martingale-problem/k-allele-realization-solves-the-k-allele-marting.md)
- [Uniqueness in law for the K-allele martingale problem with a general bounded mutation matrix](../neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-k-allele-martingale-pr.md)

## Proof depends on

- [Absorption in finite time](../fixation-and-absorption-in-the-wright-fisher-dif/ae-exists-absorbed.md)
- [Kimura's fixation probability, process form](../fixation-and-absorption-in-the-wright-fisher-dif/measure-real-fixation.md)

## Sources

- G. J. Baxter, R. A. Blythe and A. J. McKane, "Exact solution of the multi-allelic diffusion model", *Mathematical Biosciences* 209 (2007), 124–170, <https://doi.org/10.1016/j.mbs.2007.01.001>. Section, equation and page numbers as in arXiv:q-bio/0508045v1, <https://arxiv.org/abs/q-bio/0508045v1>: the model and its time unit (Section 2.1, Eqs. (3), (4) and (9), pp. 5–6), the reduction to two alleles by pooling (Section 2.4.1, Eq. (40), pp. 14–15), fixation with probability equal to the initial frequency (Section 2.4.2, p. 17), and eventual fixation, $\lim_{t \to \infty} Q^<_m(M, t) = 1$ (Section 4.1, after Eq. (115), p. 33).
- L. Ferretti and P. Ribeca, "Allelic entropy and times until loss or fixation of neutral polymorphisms", *Genes* 14 (2023), 1751, <https://doi.org/10.3390/genes14091751>: Theorem 1 (i) (Section 2.2.2, p. 4), applied to a constant population size, for which $\tau_{\max} = +\infty$; the neutral fixation probabilities $P_{fix,i} = f_{i,0}$ (Section 2.1.3, p. 4); and the pooling of the other alleles at Eq. (29) (Section 3.1, p. 6).

# Sawyer's stepping-stone clustering dichotomy

This node covers S. Sawyer's results (1976, 1979) for the neutral stepping-stone model of Kimura and Weiss on $\mathbb{Z}^d$, which extend the clustering versus coexistence dichotomy of the voter model to $N \ge 1$ genes per site and a general finite-range migration kernel, and quantify the growth of the clusters. In the discrete-generation neutral stepping-stone model without mutation, each site of $\mathbb{Z}^d$ holds $N \ge 1$ genes. In each generation every gene independently picks a parent: a migration step with a symmetric finite-range law $\mu$ on $\mathbb{Z}^d$ (with $\mu\{0\} > 0$ and support generating $\mathbb{Z}^d$), then a uniformly chosen gene at the target site, whose type it copies. The initial types are i.i.d., of type $1$ with probability $p$. By duality with coalescing random walks, two genes carry different types at time $t$ with probability $2p(1-p)$ times the probability that their ancestral lineages have not coalesced by time $t$, and two lineages coalesce almost surely if and only if their difference walk is recurrent, that is, if and only if $d \le 2$.

1. *Clustering in $d \le 2$* (Sawyer 1976): for any two genes, the probability that they carry different types tends to $0$ as $t \to \infty$.
2. *Coexistence in $d \ge 3$* (Sawyer 1976): if $0 < p < 1$, the probability that two distinct genes carry different types converges to a positive limit. For the voter model, the corresponding one-parameter family of extremal invariant measures in $d \ge 3$ is due to Holley and Liggett (1975).
3. *Block sizes* (Sawyer 1979): the population is made up of blocks, each consisting of the descendants of a single initial individual, and in $d \le 2$ it consolidates into larger and larger blocks. If $B(t)$ is the size of the block that meets a fixed colony at time $t$, then $\mathbb{E}[B(t)]$ grows like $\sqrt{t}$ for $d = 1$, like $t / \log t$ for $d = 2$ and like $t$ for $d \ge 3$, and for $d \ge 2$ the ratio $B(t)/\mathbb{E}[B(t)]$ converges in law to a gamma distribution.

For the two-dimensional voter model started from i.i.d. types of density $\theta$, J. T. Cox and D. Griffeath (1986) describe the clustering more finely (diffusive clustering): for $0 < \alpha < 1$, the density of type $1$ in the box of side $t^{\alpha/2}$ around the origin behaves, as $t \to \infty$, like a Wright–Fisher diffusion started at $\theta$ and observed at time $\log(1/\alpha)$, and the probability that two neighbouring sites disagree at time $t$ is of order $1/\log t$.

## Depends on

- [Clustering versus coexistence for the voter model on $\mathbb{Z}^d$](../../../../Probability/stochastic-processes/interacting-particle-systems/voter-model-clustering-and-coexistence.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Construction of the neutral stepping-stone model on $\mathbb{Z}^d$ with $N$ genes per site and its duality with coalescing random walks, extending [Coalescing duality of the voter model on $\mathbb{Z}^d$](../../../../Probability/stochastic-processes/interacting-particle-systems/voter-model-infinite-coalescing-duality.md).
2. Proof of the $d \le 2$ versus $d \ge 3$ dichotomy for the stepping-stone model from the recurrence or transience of the difference walk, extending [Clustering versus coexistence for the voter model on $\mathbb{Z}^d$](../../../../Probability/stochastic-processes/interacting-particle-systems/voter-model-clustering-and-coexistence.md).
3. Growth rates and gamma limit law of block sizes (Sawyer, 1979), and diffusive clustering of the two-dimensional voter model (Cox and Griffeath, 1986).

## Sources

- S. Sawyer, "Results for the stepping stone model for migration in population genetics", *The Annals of Probability* 4 (1976), 699–728.
- S. Sawyer, "A limit theorem for patch sizes in a selectively-neutral migration model", *Journal of Applied Probability* 16 (1979), 482–495.
- M. Kimura and G. H. Weiss, "The stepping stone model of population structure and the decrease of genetic correlation with distance", *Genetics* 49 (1964), 561–576.
- R. A. Holley and T. M. Liggett, "Ergodic theorems for weakly interacting infinite systems and the voter model", *The Annals of Probability* 3 (1975), 643–663.
- J. T. Cox and D. Griffeath, "Diffusive clustering in the two dimensional voter model", *The Annals of Probability* 14 (1986), 347–370.

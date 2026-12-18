# Birkner, Liu and Sturm's coalescent limits of diploid exchangeable population models

For diploid biparental population models with exchangeable offspring arrays, the gene genealogy, run in units of $1/c_N$ generations, converges to a $\Xi$-coalescent whose merger frequencies come in pairs of halves of the total offspring frequencies.

Consider a diploid population of fixed size $N$ in which the next generation consists of $V_{i,j}$ offspring of the unordered parent pair $\{i,j\}$, $\sum_{i \lt j}V_{i,j} = N$, with $(V_{i,j})$ jointly exchangeable and independent across generations; each offspring inherits one gene copy from each parent, each of the parent's two copies with probability $1/2$. Let $V_i = \sum_jV_{i,j}$, let $c_N = \frac18\frac{1}{N-1}\mathbb E[(V_1)_2]$ be the probability that two genes from distinct individuals share a parental gene, assume $c_N \to 0$, and assume $\frac{1}{2c_N}\Phi_N(dx) \to \frac{1}{(x,x)}\Xi'(dx)$ vaguely on $\Delta \setminus \{0\}$, where $\Phi_N$ is the law of the ranked frequencies $V_{(i)}/(2N)$ and $\Xi'$ is a probability measure on the simplex $\Delta$. Let $\xi^{n,N}(m)$ be the ancestral configuration of $n$ sampled genes $m$ generations back, with complete dispersion $\tilde\xi^{n,N}(m)$ forgetting the grouping into individuals.

**Theorem (Birkner, Liu and Sturm, 2018).** If $\xi^{n,N}(0) = \xi_0$ for all $N$, then

$$
\bigl(\tilde\xi^{n,N}(\lfloor t/c_N\rfloor)\bigr)_{t \ge 0} \Longrightarrow \bigl(\xi^n(t)\bigr)_{t \ge 0} \quad \text{in } D([0,\infty), \mathcal E_n),
$$

where $\xi^n$ is the $n$-$\Xi$-coalescent started from the complete dispersion of $\xi_0$, with $\Xi = \Xi' \circ \varphi^{-1}$ and $\varphi(x_1,x_2,\dots) = (x_1/2, x_1/2, x_2/2, x_2/2, \dots)$; the configuration process including the grouping into individuals converges only in finite-dimensional distributions. The theorem is annealed: it concerns the law averaged over the random pedigree and makes no statement about the conditional law of the genealogy given the pedigree. The Kingman component $\Xi(\{0\}) = \Xi'(\{0\})$ is unchanged.

## Depends on

- [The Ξ-coalescent rate matrix on partitions of a finite sample](../../../coalescent-theory/coalescents/xi-coalescent-partition-valued-ctmc-and-restrict.md)
- [Merger rates of a coalescent with simultaneous multiple collisions](../../../coalescent-theory/coalescents/xi-coalescents-simultaneous-multiple-collisions.md)

## Proof depends on

- [Möhle–Sagitov classification of the coalescent limits of Cannings models](../../../coalescent-theory/multiple-merger-coalescents/coalescent-limits-of-cannings-models/mohle-sagitov-classification-limiting-merger-rat.md)
- [Poisson construction of the Λ-coalescent](../../../coalescent-theory/coalescents/poisson-construction-of-lambda-coalescents.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Diploid exchangeable models, the total offspring numbers $V_i$, and the coalescence probability $c_N$ expressed through $\mathbb E[(V_1)_2]$.
2. Equivalence of the vague convergence of $\Phi_N/(2c_N)$ with convergence of normalised factorial moments, and the role of the pairing map $\varphi$.
3. Convergence of the ancestral chain: dispersion of genes within one individual on a fast time scale, generator convergence for completely dispersed states, and path-space convergence of the dispersed process.

## Sources

- [Birkner, Liu and Sturm, *Coalescent results for diploid exchangeable population models*, Electronic Journal of Probability (2018)](https://doi.org/10.1214/18-ejp175)

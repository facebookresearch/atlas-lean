# Identity before mutation for a pair of island lineages

Take the ancestral pair from the [frequency moment equations](island-frequency-moment-equations.md)
with $d\ge 2$ demes, $c=1$ and $b=M/2$ for $M>0$. In the [structured coalescent](../../coalescent-theory/structured-coalescent/rate.md)
these are units of $2N$ generations, with $N$ diploids per deme and $M=4Nm$ for migrant fraction $m$.
Write $\gamma=M/(d-1)$. Along the two branches run independent Poisson mutation processes,
with combined rate $\theta=4Nu\ge 0$, where $u$ is the per-generation mutation rate per lineage.

Let $p_s(\theta)$ and $p_a(\theta)$ be the probabilities of no mutation before coalescence when the two
lineages [start together or apart](../../coalescent-theory/structured-coalescent/pair-state.md), respectively.
With $D=\theta^2+\theta(1+d\gamma)+\gamma$, these probabilities and the probability $\bar p$ for a pair
sampled from the whole population are

$$
p_s(\theta)=\frac{\theta+\gamma}{D},\qquad
p_a(\theta)=\frac{\gamma}{D},\qquad
\bar p(\theta)=\frac{p_s(\theta)}d+\frac{d-1}d p_a(\theta)=\frac{\gamma+\theta/d}{D}.
$$

For the coalescence time $S$ of the within-deme pair,

$$
p_s(\theta)=\mathbb E[e^{-\theta S}],\qquad -p_s'(0+)=\mathbb E[S]=d.
$$

## Depends on

- [Frequency moments and the ancestral pair on symmetric islands](island-frequency-moment-equations.md)
- [State of two lineages in the island model](../../coalescent-theory/structured-coalescent/pair-state.md)
- [Transition rates of the two-lineage structured coalescent](../../coalescent-theory/structured-coalescent/rate.md)
- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Independent mutation counts on a finite genealogy](../../coalescent-theory/site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md)

## Proof depends on

- [Transition rates of the two-lineage structured coalescent](../../coalescent-theory/structured-coalescent/rate.md)

## Sources

- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
  [author's final TeX version](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), §1.2.1, pp. 10–11
  (marking the branches); §4.5, p. 148; §4.6, pp. 150–152, Theorems 4.12–4.13 and their proofs, (4.10)–(4.13);
  §4.6.3, p. 154, display for homozygosity following (4.17). Here $d$ is Durrett's $n$ and $p_a$ his $p_d$.
- R. A. Blythe, *Ordering in voter models on networks: Exact reduction to a single-coordinate diffusion*,
  J. Phys. A: Math. Theor. 43 (2010), 385003, [arXiv:1006.1557v2](https://arxiv.org/abs/1006.1557v2),
  §4, pp. 8–9, §5, (29)–(31), and §7.1, first paragraph (pair rates before marking the branches).

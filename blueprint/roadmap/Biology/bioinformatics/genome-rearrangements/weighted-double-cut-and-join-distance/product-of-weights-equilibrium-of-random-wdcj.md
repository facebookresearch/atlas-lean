# Product-of-weights equilibrium of random wDCJ

This page is about a random model of genome evolution by weighted double cut and join (wDCJ) operations. It answers this question: which probability distribution on weighted genomes is the equilibrium distribution of the model's Markov chain, and how are the edge weights distributed at equilibrium?

A *genome* $g$ on a set of $2n$ extremities is a perfect matching on these extremities, that is, a set $E(g)$ of $n$ disjoint edges. The genome is *weighted* when each edge $e \in E(g)$ has a nonnegative weight $w(e)$. The total weight $W(g)$ is the sum of the weights of the edges of $g$. A DCJ on $g$ deletes two edges $ab$ and $cd$ and adds either the edges $ac$ and $bd$ or the edges $ad$ and $bc$.

Consider the Markov chain on weighted genomes (perfect matchings on $2n$ extremities with nonnegative edge weights) in which each step picks two edges $ab$, $cd$ uniformly at random, reconnects them by a DCJ, draws $x$ uniformly in $[0, w(ab)]$ and $y$ uniformly in $[0, w(cd)]$, and assigns weight $x + y$ to one new edge and $w(ab) + w(cd) - x - y$ to the other, each with probability $1/2$. Each of the two possible reconnections is also chosen with probability $1/2$. Each step keeps the total weight $W(g)$ unchanged, so the chain moves among the weighted genomes with one fixed total weight.

The *equilibrium distribution* of the chain is a probability distribution $\Pi$ on these weighted genomes that one step of the chain leaves unchanged. "Proportional to" ($\propto$) means equal up to a constant factor that does not depend on $g$. The *symmetric Dirichlet law with parameter $2$* is the law of a vector $(p_e)_{e \in E(g)}$ of nonnegative numbers with sum $1$ whose density is proportional to $\prod_{e \in E(g)} p_e$. Here the vector is the rescaled weight vector, $p_e = w(e)/W(g)$. A *Gamma law of shape $2$* (scale $1$) is the law on $t \ge 0$ with density proportional to $t e^{-t}$.

**Proposition.** The equilibrium distribution of this chain gives a genome $g$ probability proportional to $\prod_{e \in E(g)} w(e)$. Consequently, at equilibrium the weight vector follows a symmetric Dirichlet law with parameter $2$: an equilibrium genome is a uniformly random perfect matching with independent Gamma-distributed weights of shape $2$, rescaled to the total weight.

## Depends on

None.

## Proof depends on

None.

## Expansion

One checks detailed balance. Let $P(g_1, g_2)$ be the transition probability of the chain from the weighted genome $g_1$ to the weighted genome $g_2$, and let $\Pi(g) \propto \prod_{e \in E(g)} w(e)$. Detailed balance means $\Pi(g_1)P(g_1, g_2) = \Pi(g_2)P(g_2, g_1)$ for all $g_1$ and $g_2$, and it implies that $\Pi$ is the equilibrium distribution. When $g_1$ and $g_2$ differ by one reconnection, the forward and backward transition probabilities are ratios of edge weights such that this equation holds.

## Sources

- G. Fertin, G. Jean and E. Tannier, "Algorithms for computing the double cut and join distance on both gene order and intergenic sizes", *Algorithms for Molecular Biology* 12 (2017), section "A probabilistic model of evolution by wDCJ", Proposition 13 and the remark after its proof. <https://doi.org/10.1186/s13015-017-0107-y> (PMC5460591)

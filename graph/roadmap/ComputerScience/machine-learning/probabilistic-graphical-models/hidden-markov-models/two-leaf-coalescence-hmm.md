# Summing out recombinations gives the two-leaf threading HMM

Use the [two-leaf DSMC weights](two-leaf-dsmc-threading-weights.md), including the one-site case.
For adjacent root indices $j,b$, sum the boundary weight over the null mark and both possible
cut branches. The resulting transition weight is

$$
A(j,b)=\sum_r H(j,r,b)
=u_j\mathbf 1_{j=b}+\frac{2(1-u_j)}{C_j}\sum_{k=0}^{\min(j,b)}R_j(k)P_k(b).
$$

Use the [hidden Markov model](hmm.md) with states $(t,j)$ for the attachments to the retained
branch at site $t$, $0\le t\le T$, $0\le j\le K$. The initial weight is $p_j$ on layer zero,
and transitions from $(t,j)$ to $(t+1,b)$ have weight $A(j,b)$. The observation at $t$ is the
tagged column $(t,x_t)$; its emission weight at $(t,j)$ is $E_t(j)$. Every other initial,
transition and mismatched-layer emission weight is zero.

For every sequence $z$ of root indices, the [joint path weight](path-prob.md) of the corresponding
path $((0,z_0),\ldots,(T,z_T))$ is the coalescence marginal

$$
w(z)=\sum_r W(z,r)
=p_{z_0}E_0(z_0)\prod_{t=0}^{T-1}\bigl[A(z_t,z_{t+1})E_{t+1}(z_{t+1})\bigr].
$$

All paths that depart from their prescribed layers have weight zero. The [likelihood](likelihood.md)
is $L=\sum_{z,r}W(z,r)$, and the paths with positive weight correspond precisely to the $z$
that admit at least one mark sequence with $W(z,r)>0$. No local renormalization is performed.

## Depends on

- [Two-leaf threading weights in the discretized coalescent](two-leaf-dsmc-threading-weights.md)
- [Hidden Markov model](hmm.md)
- [Joint weight of a state path and the observations](path-prob.md)
- [Likelihood of the observations](likelihood.md)

## Proof depends on

- [Product of sums over default-padded tuples](../../../../Combinatorics/elementary-enumeration/functions-with-prescribed-values/sum-pi-finset-on-prod.md):
  take every boundary as active, with the full mark alphabet, null default and factor
  $r_t\mapsto H(z_t,r_t,z_{t+1})$.

## Sources

- M. D. Rasmussen, M. J. Hubisz, I. Gronau and A. Siepel,
  [*Genome-wide inference of ancestral recombination graphs*](https://journals.plos.org/plosgenetics/article?id=10.1371/journal.pgen.1004342),
  PLOS Genetics 10(5) (2014), e1004342, Figure 3 and equations (18)–(20), pp. 19–20;
  [Text S1](https://journals.plos.org/plosgenetics/article/file?type=supplementary&id=info:doi/10.1371/journal.pgen.1004342.s022),
  p. 3, equations (S5)–(S6). The tags encode the paper's position-specific state sets in one
  finite state set.

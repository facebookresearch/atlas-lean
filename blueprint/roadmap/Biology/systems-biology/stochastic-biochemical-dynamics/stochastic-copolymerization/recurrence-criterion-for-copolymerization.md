# Recurrence criterion for copolymerization

This page concerns a stochastic copolymerization process in which monomers attach to and detach from the end of a polymer. It answers the question of which values of the attachment and detachment rates make the process positive recurrent, null recurrent or transient.

**Setting.** A polymer is a finite word over monomer types $\mathcal M=\{M_1,\dots,M_d\}$, the empty word being the root. The **copolymerization process** is the continuous-time Markov chain $X(t)$ on the tree of words in which a monomer $M_i$ attaches to the end of the current polymer at rate $k_i^+>0$, independently of the polymer, and the last monomer detaches at rate $k_i^->0$ if it is of type $M_i$. Let

$$\alpha=\sum_{i=1}^d\frac{k_i^+}{k_i^-}.$$

**Theorem.** $X$ is positive recurrent if $\alpha<1$, null recurrent if $\alpha=1$, and transient if $\alpha>1$.

## Expansion

The chain is a nearest-neighbour random walk on a $d$-ary tree, and it is reversible: the measure $\mu(x)=\prod_{\text{letters } M_i\text{ of }x}k_i^+/k_i^-$ satisfies detailed balance, and its total mass $\sum_{n\ge0}\alpha^n$ is finite exactly when $\alpha<1$; at $\alpha=1$ the walk is null recurrent and for $\alpha>1$ it escapes along a random infinite branch.

## Sources

- D. F. Anderson, J. Ma, P. Gagrani, "Mathematical analysis for a class of stochastic copolymerization processes", *Bulletin of Mathematical Biology* 88(2) (2026), 15, Theorem 3.1, <https://doi.org/10.1007/s11538-025-01585-0> (preprint arXiv:2510.05383).

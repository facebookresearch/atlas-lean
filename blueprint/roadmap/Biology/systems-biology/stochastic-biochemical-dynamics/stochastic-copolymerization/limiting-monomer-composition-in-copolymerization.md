# Limiting monomer composition in copolymerization

This page concerns a stochastic copolymerization process in its transient regime, where the polymer grows without bound. It answers the question of what fraction of each monomer type the growing polymer contains in the long run, as a function of the attachment and detachment rates.

**Setting.** A polymer is a finite word over monomer types $\mathcal M=\{M_1,\dots,M_d\}$, the empty word being the root. The **copolymerization process** is the continuous-time Markov chain $X(t)$ on the tree of words in which a monomer $M_i$ attaches to the end of the current polymer at rate $k_i^+>0$, independently of the polymer, and the last monomer detaches at rate $k_i^->0$ if it is of type $M_i$. Let $\sigma_i(t)$ be the fraction of type-$i$ monomers in $X(t)$ (taken to be zero when $X(t)$ is the root), and

$$\alpha=\sum_{i=1}^d\frac{k_i^+}{k_i^-}.$$

**Theorem.** If $\alpha>1$, then for each $i$, almost surely,
$$\lim_{t\to\infty}\sigma_i(t)=\bar\sigma_i=\frac{k_i^+}{m+k_i^-},$$
where $m>0$ is the unique solution of $\sum_{r=1}^d k_r^+/(m+k_r^-)=1$.

## Expansion

In the transient case let $F_i$ be the probability that a polymer ending in $M_i$ ever loses that last monomer; first-step analysis gives $F_i=k_i^-/\bigl(k_i^-+\sum_rk_r^+(1-F_r)\bigr)$, solved by $F_i=k_i^-/(m+k_i^-)$ (Propositions 4.3 and 4.4). The sequence of permanently attached monomers is a Markov chain whose stationary law is $\bar\sigma$ (Theorem 4.2, Proposition 4.5), which yields the composition.

## Sources

- D. F. Anderson, J. Ma, P. Gagrani, "Mathematical analysis for a class of stochastic copolymerization processes", *Bulletin of Mathematical Biology* 88(2) (2026), 15, Theorem 4.1, <https://doi.org/10.1007/s11538-025-01585-0> (preprint arXiv:2510.05383).

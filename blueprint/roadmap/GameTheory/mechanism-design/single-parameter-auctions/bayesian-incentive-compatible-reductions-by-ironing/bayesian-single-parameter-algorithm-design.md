# Bayesian single-parameter algorithm design

Agents $i = 1, \dots, n$ have values $v_i \in [0, 1]$ for being served, drawn from a product distribution $F = F_1 \times \dots \times F_n$ with distribution functions $F_i$ and densities $f_i$. An algorithm $A$ maps a value profile $v$ to a possibly random allocation $x(v) \in \{0, 1\}^n$; with a cost function $c$ on allocations, its welfare is $\sum_i v_i x_i(v) - c(x(v))$, and its *Bayesian welfare* $\bar A$ is the expected welfare over $v \sim F$. $A$ is a *Bayesian $\beta$-approximation* if $\bar A \ge \mathbb E_v[\mathrm{OPT}(v)] / \beta$. The *interim allocation rule* of agent $i$ is $x_i(v_i) = \mathbb E[x_i(v) \mid v_i]$, and $A$ is *monotone* for $F$ if every $x_i(v_i)$ is non-decreasing. A mechanism is *Bayesian incentive compatible* (BIC) if truthful reporting is a Bayes–Nash equilibrium: when the other agents report their values truthfully, reporting truthfully is a best response. In the *ideal model* the distribution and the interim allocation rules are known exactly.

## Depends on

None.

## Proof depends on

None.

## Sources

- Jason D. Hartline and Brendan Lucier, "Bayesian Algorithmic Mechanism Design", Proceedings of the 42nd ACM Symposium on Theory of Computing (STOC 2010), 301–310, doi:10.1145/1806689.1806732, Section 2 (pp. 302–303).

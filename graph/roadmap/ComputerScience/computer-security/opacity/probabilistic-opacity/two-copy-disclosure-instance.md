# The two-copy disclosure instance of a POMDP

Let $\mathcal A$ be a finite POMDP with state set $Q$, initial state $q_0$, finite action set $\mathit{Act}$, finite transition-label alphabet $\Sigma$, and state-observation equivalence $\sim$. For each enabled state-action pair, the transition law is a distribution on $\Sigma\times Q$; equivalent states enable the same actions. A run starts at $q_0$ and alternates states with action–label pairs, following only transitions of positive probability. Assume each state reachable by a finite run enables at least one action. For $F\subseteq Q$, fix one of two objectives and let $E$ be the set of infinite runs that visit $F$ infinitely often for the Büchi objective, or only finitely often for the co-Büchi objective.

The two-copy instance is the triple $(\mathcal A',\Phi,\mathcal O)$. The process $\mathcal A'$ has states $(q,i)$ for $q\in Q$ and $i\in\{1,2\}$, plus a fresh initial state $q_\iota$. Within each copy, the transitions retain the original actions, labels, and probabilities. At $q_\iota$ the only enabled action is a fresh action $\alpha_\iota$; it enters $(q_0,i)$ with probability $1/2$ and label $a_i$, where $a_1$ and $a_2$ are distinct and outside $\Sigma$. These are all the transitions. The state $q_\iota$ is alone in its observation class, and $(q,i)\sim'(r,j)$ exactly when $q\sim r$.

For $i\in\{1,2\}$, let $j_i$ lift a run of $\mathcal A$ into copy $i$ and prepend $q_\iota$ and the pair $(\alpha_\iota,a_i)$. If $R$ is the set of infinite runs of $\mathcal A$, the secret is $\Phi=j_1(E)\cup j_2(R)$. The observer's word $\mathcal O$ is obtained by erasing $q_\iota$ and the two new initial action–label pairs, replacing each $(q,i)$ by $q$, and retaining the original action–label pairs. State symbols and action–label symbols are treated as disjoint. In particular, $\mathcal O(j_i(\rho))=\rho$ for every $\rho\in R$.

## Depends on

- [Finite POMDPs](../../../heuristic-search-and-planning/partially-observable-planning/finite-pomdps.md)

## Proof depends on

None.

## Sources

- Béatrice Bérard, Krishnendu Chatterjee and Nathalie Sznajder, "Probabilistic Opacity for Markov Decision Processes", Information Processing Letters 115(1), 52–59 (2015), doi:10.1016/j.ipl.2014.09.001; arXiv:1407.4225v2, Section 4.2, proof of Theorem 13, Figure 2 and pp. 5–6.

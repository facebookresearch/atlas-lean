# Random assignment with quotas and ordinal axioms

Let $N$ be a finite set of agents and $A$ a finite set of object types, each $a \in A$ with a supply (quota) $q_a$, a positive integer counting identical copies, where $\sum_{a \in A} q_a \ge |N|$; objects of one type are identical for all agents. Each agent $i$ has a strict preference $\succ_i$ over $A$, and $\mathcal{P}$ is the set of strict preferences over $A$. A *random assignment* is a matrix $P = [p_{i,a}]_{i \in N, a \in A}$ of probabilities with $\sum_{i \in N} p_{i,a} \le q_a$ for every $a$ and $\sum_{a \in A} p_{i,a} = 1$ for every $i$; row $P_i$ is agent $i$'s random allocation, and $\mathcal{R}$ is the set of random assignments. A *mechanism* is a map $\varphi : \mathcal{P}^N \to \mathcal{R}$; it satisfies a property of random assignments if $\varphi(\succ)$ has it at $\succ$ for every profile $\succ \in \mathcal{P}^N$.

For $a \in A$ let $U(\succ_i, a) = \{ b \in A : b \succeq_i a \}$ and let $F(\succ_i, a, P_i) = \sum_{b \in U(\succ_i, a)} p_{i,b}$ be agent $i$'s *surplus* at $a$. $P_i$ *stochastically dominates* $R_i$ at $\succ_i$ if $F(\succ_i, a, P_i) \ge F(\succ_i, a, R_i)$ for all $a \in A$, and $P$ stochastically dominates $R$ at $\succ$ if this holds for every agent. At a profile $\succ$, a random assignment $P$ is

- *sd-efficient* if no random assignment $R \ne P$ stochastically dominates $P$ at $\succ$;
- *non-wasteful* if for all $i \in N$ and $a \in A$ with $p_{i,a} > 0$, $\sum_{j \in N} p_{j,b} = q_b$ for every $b \succ_i a$;
- *sd-envy-free* if for all $i, j \in N$, $P_i$ stochastically dominates $P_j$ at $\succ_i$;
- *ordinally fair* if for all $a \in A$ and all $i, j \in N$ with $p_{i,a} > 0$, $F(\succ_i, a, P_i) \le F(\succ_j, a, P_j)$.

A mechanism $\varphi$ is *weakly invariant* if for all $\succ \in \mathcal{P}^N$, $i \in N$, $a \in A$ and $\succ'_i \in \mathcal{P}$ with $U(\succ'_i, a) = U(\succ_i, a)$ and $\succ'_i$ and $\succ_i$ inducing the same order on that set, $\varphi_{i,a}(\succ) = \varphi_{i,a}(\succ'_i, \succ_{-i})$.

Two special cases: unit supplies with $|A| = |N|$, the setting of the random-assignment pages of social choice, and a *null object* with supply at least $|N|$ standing for remaining unassigned, objects ranked below it being unacceptable.

## Depends on

None: the model uses only finite sets, strict orders and real matrices.

## Proof depends on

None: a definition has no proof.

## Sources

- Tadashi Hashimoto, Daisuke Hirata, Onur Kesten, Morimitsu Kurino and M. Utku Ünver, "Two axiomatic approaches to the probabilistic serial mechanism", Theoretical Economics 9 (2014), 253–277, Sections 2–3 (Definitions 1 and 2). <https://doi.org/10.3982/TE1010>

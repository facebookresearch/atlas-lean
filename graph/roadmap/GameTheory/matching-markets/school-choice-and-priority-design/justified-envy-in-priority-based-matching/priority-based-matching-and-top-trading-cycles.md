# Priority-based matching and top trading cycles

A *priority-based matching problem* has a finite set $I$ of agents, a finite set $S$ of objects, a strict preference $P_i$ of each agent $i$ over $S \cup \{i\}$, where $i$ stands for remaining unassigned (with weak version $R_i$), and a strict priority order $\succ_s$ of each object $s$ over $I$. A *matching* $\mu$ assigns each agent an object or himself, $\mu(i) \in S \cup \{i\}$, with each object assigned to at most one agent. $\mu$ *Pareto dominates* $\nu$ if $\mu(i) \mathrel{R_i} \nu(i)$ for all $i$ and $\mu(i) \mathrel{P_i} \nu(i)$ for some $i$, and $\mu$ is *Pareto efficient* if no matching Pareto dominates it.

An agent-object pair $(i, s)$ *blocks* $\mu$ if $s \mathrel{P_i} \mu(i)$ and either $s$ is assigned to no agent under $\mu$ or $s = \mu(j)$ for some agent $j$ with $i \succ_s j$; the matching is *blocked by an agent* if $i \mathrel{P_i} \mu(i)$ for some agent.

A *mechanism* $\varphi$ selects a matching $\varphi(P, \succ)$ for every problem with the fixed sets $I$ and $S$. It is *Pareto efficient* if it selects only Pareto-efficient matchings, and *strategy-proof* if

$$\varphi(P, \succ)(i) \mathrel{R_i} \varphi(P'_i, P_{-i}, \succ)(i)$$

for all problems, agents $i$ and preferences $P'_i$.

*Top trading cycles* (TTC) computes a matching in steps. Initially every agent and object is available. In each step every available agent with an acceptable available object points to her most preferred available object; an available agent with none is assigned to herself and becomes unavailable; every available object points to the available agent with the highest priority for it. Each agent in a cycle $s_1 \to i_1 \to s_2 \to \dots \to i_K \to s_1$ of this pointing receives the object she points to, and the agents and objects of the cycles become unavailable. The algorithm stops when no agent can be assigned; $\mathrm{TTC}(P, \succ)$ is the resulting matching.

## Expansion

Statement prerequisites:

None: the model uses only finite sets and strict orders.

Proof prerequisites:

None: a definition has no proof. That some cycle exists while an available agent points to an object is part of the source's description of the algorithm.

## Sources

- Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier Tercieux, "Efficiency, justified envy, and incentives in priority-based matching", American Economic Review: Insights 2 (2020), 425–442, Section I and Section I.A. <https://doi.org/10.1257/aeri.20190307>

# House allocation and trading-cycles mechanisms

Let $I$ be a finite set of agents and $H$ a finite set of houses with $|H| > |I|$. Each agent $i$ has a strict preference $\succ_i$ over $H$, with weak version $\succeq_i$; $\mathcal P$ is the set of preference profiles. A *submatching* is a one-to-one map $\sigma : J \to H$ from some $J \subseteq I$; $I_\sigma$ and $H_\sigma$ are its matched agents and houses, and $\bar I_\sigma = I \setminus I_\sigma$, $\bar H_\sigma = H \setminus H_\sigma$ the unmatched ones. Submatchings are ordered by inclusion of their graphs. A *matching* is a submatching with $I_\sigma = I$, and $\bar{\mathcal M}$ denotes the submatchings that are not matchings. A *mechanism* $\varphi$ maps each profile to a matching. A matching $\mu$ is *Pareto efficient* if no matching $\nu$ has $\nu(i) \succeq_i \mu(i)$ for all $i$ and $\nu(i) \succ_i \mu(i)$ for some $i$. A mechanism is Pareto efficient if all its outcomes are. Write $\varphi_i(\succ)$ for the house of agent $i$ at profile $\succ$. The mechanism is *group strategy-proof* if no $J \subseteq I$ and reports $\succ'_J$ give $\varphi_i(\succ'_J, \succ_{-J}) \succeq_i \varphi_i(\succ)$ for all $i \in J$ with strict preference for some $j \in J$.

A *structure of control rights* assigns to every $\sigma \in \bar{\mathcal M}$ and every $h \in \bar H_\sigma$ an agent $c_\sigma(h) \in \bar I_\sigma$ who *controls* $h$ at $\sigma$, together with a type $b_\sigma(h) \in \{\text{ownership}, \text{brokerage}\}$. The agent *owns* $h$ if the type is ownership and *brokers* $h$ otherwise. It is *consistent* if it satisfies the following.

- (R1) At each $\sigma$ at most one house is brokered.
- (R2) If $i$ is the only unmatched agent at $\sigma$, then $i$ owns all unmatched houses.
- (R3) An agent who brokers a house at $\sigma$ controls no other house at $\sigma$.
- For submatchings $\sigma \subsetneq \sigma' \in \bar{\mathcal M}$ and an agent $i \in \bar I_{\sigma'}$ who owns $h \in \bar H_{\sigma'}$ at $\sigma$, requirements R4–R6 hold.
    - (R4) $i$ owns $h$ at $\sigma'$.
    - (R5) If $i'$ brokers $h'$ at $\sigma$ with $i' \in \bar I_{\sigma'}$ and $h' \in \bar H_{\sigma'}$, then $i'$ brokers $h'$ at $\sigma'$ or $i$ owns $h'$ at $\sigma'$.
    - (R6) If $i' \in \bar I_{\sigma'}$ controls $h' \in \bar H_{\sigma'}$ at $\sigma$, then $i'$ owns $h$ at $\sigma \cup \{(i, h')\}$.

The *trading-cycles algorithm* for a structure satisfying R1–R3 starts from $\sigma_0 = \emptyset$. In round $r$, every unmatched house points to the agent who controls it at $\sigma_{r-1}$. A broker, if there is one, points to his most preferred house among the houses owned at $\sigma_{r-1}$; every other unmatched agent points to his most preferred unmatched house. Each agent in a cycle of this pointing receives the house he points to. $\sigma_r$ adds these pairs to $\sigma_{r-1}$, and the algorithm stops when all agents are matched. A mechanism is a *trading-cycles mechanism* if its outcomes are those of the algorithm run with some consistent structure of control rights.

## Depends on

None: the model uses only finite sets, strict orders and maps between them.

## Proof depends on

None: a definition has no proof. That a cycle exists in each round, that cycles are disjoint and that the algorithm stops are part of the source's description: each agent and each house points to exactly one object of the other kind, and every round matches at least one pair.

## Sources

- Marek Pycia and M. Utku Ünver, "Incentive compatible allocation and exchange of discrete resources", Theoretical Economics 12 (2017), 287–329, Section 2 and Definitions 2–3 with requirements R1–R6 and the algorithm (Section 3.3), under the source's simplifying assumption |H| > |I|. <https://doi.org/10.3982/TE2201>

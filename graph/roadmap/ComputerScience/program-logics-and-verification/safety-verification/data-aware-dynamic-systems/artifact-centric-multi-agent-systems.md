# Artifact-centric multi-agent systems

An artifact-centric multi-agent system composes an environment, which holds the artifacts, with finitely many agents; every local state is a finite relational database over a fixed domain, and the system moves by synchronous joint actions with data parameters.

Fix a countable interpretation domain $U$, possibly infinite. For a relational schema $\mathcal{D}$, write $\mathcal{D}(U)$ for the set of instances of $\mathcal{D}$ over $U$, each relation symbol being interpreted by a finite relation over $U$.

**Agents.** An *agent* over $U$ is a triple $A = \langle \mathcal{D}, \mathit{Act}, \mathit{Pr} \rangle$ of a schema $\mathcal{D}$ (its local schema), a finite set $\mathit{Act}$ of action types $\alpha(\vec p)$, each with a tuple $\vec p$ of parameter variables, and a protocol function $\mathit{Pr}\colon \mathcal{D}(U) \to 2^{\mathit{Act}(U)}$. Here $\mathit{Act}(U)$ is the set of ground actions $\alpha(\vec u)$ with $\alpha(\vec p) \in \mathit{Act}$ and $\vec u \in U^{|\vec p|}$, and the protocol gives the ground actions enabled at each local state $l \in \mathcal{D}(U)$.

**Systems.** For agents $A_i = \langle \mathcal{D}_i, \mathit{Act}_i, \mathit{Pr}_i \rangle$, $0 \le i \le n$, over $U$ (where $A_0$ plays the environment), an *artifact-centric multi-agent system* (AC-MAS) is a triple $P = \langle \mathit{Ag}, s_0, \tau \rangle$ with $\mathit{Ag} = \{A_0, \dots, A_n\}$, an initial global state $s_0 \in \prod_i \mathcal{D}_i(U)$, and a global transition function

$$
\tau\colon \prod_i \mathcal{D}_i(U) \times \mathit{Act}(U) \to 2^{\prod_i \mathcal{D}_i(U)}, \qquad \mathit{Act}(U) = \mathit{Act}_0(U) \times \dots \times \mathit{Act}_n(U),
$$

where $\tau(\langle l_0, \dots, l_n \rangle, \langle \alpha_0(\vec u_0), \dots, \alpha_n(\vec u_n) \rangle)$ is defined whenever $\alpha_i(\vec u_i) \in \mathit{Pr}_i(l_i)$ for every $i$.

**Runs and indistinguishability.** A global state $s'$ is a *successor* of $s$, written $s \to s'$, if $s' \in \tau(s, \vec\alpha(\vec u))$ for some joint ground action $\vec\alpha(\vec u)$ enabled by every local protocol at $s=\langle l_0,\dots,l_n\rangle$, that is, with $\alpha_i(\vec u_i)\in\mathit{Pr}_i(l_i)$ for every $i$. The relation $\to$ is assumed serial (every global state has a successor; for instance, every agent has a skip action, enabled at every local state, that changes nothing). A *run* from $s$ is an infinite sequence $r$ with $r(0) = s$ and $r(k) \to r(k+1)$ for all $k$; $S$ is the set of global states reachable from $s_0$ along runs. Two reachable global states $s = \langle l_0, \dots, l_n \rangle$ and $s' = \langle l'_0, \dots, l'_n \rangle$ are *indistinguishable* for agent $A_i$, written $s \sim_i s'$, if $l_i = l'_i$. Each global state $s$ determines an instance $D_s$ of the global schema $\mathcal{D}_0 \cup \dots \cup \mathcal{D}_n$, interpreting each relation symbol by the union of its interpretations in the local states, and $\mathrm{adom}(s)$ is the active domain of $D_s$.

## Depends on

- [Relational schema](../../../databases/dependencies-and-the-chase/relational-schema.md)
- [Database instance](../../../databases/dependencies-and-the-chase/instance.md)
- [Active domain of a database instance](../../../databases/dependencies-and-the-chase/active-domain.md)

## Proof depends on

None.

## Sources

- Francesco Belardinelli, Alessio Lomuscio and Fabio Patrizi, "Verification of Agent-Based Artifact Systems", Journal of Artificial Intelligence Research 51, pp. 333–376, 2014, <https://doi.org/10.1613/jair.4424>; read in its open-access copy at <https://jair.org/index.php/jair/article/download/10910/26015>; Definition 2.2 (instances over a countable interpretation domain) in Section 2.1, p. 339, and Definitions 2.6 (agents) and 2.7 (artifact-centric multi-agent systems), with the transition relation, runs, the seriality assumption, reachable states, epistemic indistinguishability and the global instance of a state, in Section 2.2, pp. 341–342.

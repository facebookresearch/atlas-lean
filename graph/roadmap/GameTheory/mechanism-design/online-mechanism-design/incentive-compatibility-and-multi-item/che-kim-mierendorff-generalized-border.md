# Generalized reduced-form auctions

Che, Kim and Mierendorff extended Border's theorem beyond single-object auctions: when allocations must respect hierarchical capacity constraints, an interim allocation is feasible exactly when Border-type inequalities hold, which they prove with a max-flow min-cut argument.

**Setting.** Use the notation of the [interim reduced form](interim-reduced-form-auction.md): $n$ agents with independent finite types $t_i\in T_i$ of probability $f_i(t_i)>0$. Let $\mathcal{H}$ be a laminar family of subsets of $N=\{1,\dots,n\}$ (any two members are disjoint or nested) with capacities $c_S\ge 0$. An ex post allocation $q(t)\in[0,1]^n$ is feasible if

$$
\sum_{i\in S}q_i(t)\le c_S\qquad\text{for all }S\in\mathcal{H}\text{ and }t\in T .
$$

Interim allocations are $Q_i(t_i)=\mathbb{E}_{t_{-i}}[q_i(t_i,t_{-i})]$. For $J\subseteq N$ define the rank

$$
r(J)=\max\Bigl\{\sum_{i\in J}x_i: x\in[0,1]^n,\ \sum_{i\in S}x_i\le c_S\ \text{for all }S\in\mathcal{H}\Bigr\}.
$$

**Theorem (Che, Kim and Mierendorff 2013).** An interim allocation $Q$ is the interim form of a feasible ex post allocation if and only if for all subsets $A_i\subseteq T_i$

$$
\sum_{i=1}^n\sum_{t_i\in A_i}f_i(t_i)\,Q_i(t_i)\le\mathbb{E}\bigl[r(\{i:t_i\in A_i\})\bigr].
$$

**Remark.** With $\mathcal{H}=\{N\}$ and $c_N=1$, $r(J)=\min(\lvert J\rvert,1)$ and the right side is $1-\prod_i(1-\sum_{A_i}f_i)$, recovering Border's inequalities.

## Depends on

- [Interim reduced form of an auction](interim-reduced-form-auction.md)

## Proof depends on

None.

## Expansion

- Necessity: for any feasible $q$, the left side is the expected total allocation to agents whose types lie in their sets $A_i$, which at each profile is at most $r$ of that set of agents.
- Sufficiency: build a flow network with a source, nodes for agent-type pairs and, for each type profile, a copy of the tree of the laminar family, in which a root and the singletons are added where they are missing, no singleton has a capacity above $1$, and all capacities are multiplied by the probability of the profile; a feasible $q$ with interim form $Q$ is a flow saturating the agent-type arcs.
- By max-flow min-cut, saturation holds iff every cut has capacity at least the total demand, and the laminar structure reduces the cut conditions to the stated inequalities indexed by type subsets.

## Sources

- [Che, Kim and Mierendorff, Generalized Reduced-Form Auctions: A Network-Flow Approach, Econometrica 81 (2013)](https://doi.org/10.3982/ecta11405)

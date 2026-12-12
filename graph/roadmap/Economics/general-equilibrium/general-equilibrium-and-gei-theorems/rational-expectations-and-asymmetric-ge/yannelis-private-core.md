# Yannelis nonemptiness of the private core

In a differential information economy where every agent's allocation must be measurable with respect to her own information, and coalitions block using only privately measurable reallocations, the private core is nonempty.

**Setting.** Use the differential information exchange economy of Radner: finite $\Omega$ with prior $\mu(\omega)>0$, finitely many agents $i\in I$ with partitions $\mathcal{F}_i$, $\mathcal{F}_i$-measurable endowments $e_i\gg 0$, measurable consumption sets $X_i$, and ex ante utilities $V_i$ with each $u_i(\omega,\cdot)$ continuous, concave and strictly increasing.

**Definition (Private core).** An allocation $x=(x_i)$ with $x_i\in X_i$ is feasible if $\sum_ix_i(\omega)\le\sum_ie_i(\omega)$ for all $\omega$. A nonempty coalition $S\subseteq I$ blocks $x$ if there are $y_i\in X_i$, $i\in S$, with

$$
\sum_{i\in S}y_i(\omega)\le\sum_{i\in S}e_i(\omega)\ \text{ for all }\omega\in\Omega,\qquad V_i(y_i)>V_i(x_i)\ \text{ for all }i\in S.
$$

The private core is the set of feasible allocations that no coalition blocks.

**Theorem (Yannelis 1991).** The private core is nonempty.

## Expansion

- Define the NTU game whose payoff set for $S$ is the comprehensive hull of utility vectors from $S$-feasible measurable allocations; it is closed and bounded above by finiteness of $\Omega$.
- Show balancedness: for balancing weights $(w_S)$, the plan $y_i=\sum_{S\ni i}w_Sy_i^S$ is $\mathcal{F}_i$-measurable because $X_i$ is a convex cone, and is feasible for $I$.
- Concavity of $V_i$ gives $V_i(y_i)\ge\min_{S\ni i}V_i(y_i^S)$, so the grand coalition achieves every balanced payoff.
- Apply Scarf's core existence theorem for balanced NTU games.

## Depends on

- [Radner equilibrium with differential information](radner-differential-information.md)

## Proof depends on

None.

## Sources

- Yannelis, N. C. (1991). [The core of an economy with differential information, *Economic Theory* 1, 183-197](https://doi.org/10.1007/bf01211533).

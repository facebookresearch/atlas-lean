# Citanna-Kajii-Villanacci constrained suboptimality

In incomplete markets with several goods, generic equilibria can be Pareto improved by small policy interventions that respect the asset structure, once the policy space is rich enough.

**Setting.** Two periods, $S$ states, $L\ge 2$ goods, $H\ge 2$ households with smooth utilities, real assets with $0<J<S$. A policy is a parameter $\tau$ in an open set $T\subseteq\mathbb{R}^m$ with $\tau=0$ the laissez-faire economy, such as asset taxes or date-zero lump-sum transfers; let $\tau\mapsto(U^h(\tau))_h$ be utilities at the equilibrium selected near a regular equilibrium. Assume

$$
m\ge H .
$$

**Theorem (Citanna, Kajii and Villanacci 1998).** Under the source's conditions on the instruments, for an open dense set of economies every equilibrium is regular and the derivative of $\tau\mapsto(U^h(\tau))_h$ at $\tau=0$ has rank $H$. Consequently there are arbitrarily small $\tau$ with

$$
U^h(\tau)>U^h(0)\qquad\text{for all }h,
$$

so the equilibrium is constrained suboptimal.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Write equilibrium and first-order conditions as a smooth system in allocations, prices and $\tau$, and show regularity for generic economies.
- Express the failure of a Pareto improvement as solvability of an augmented system with Lagrange multipliers on the utility gradients.
- Show by transversality that the augmented system has more equations than unknowns when $m\ge H$ and $L\ge 2$, so it generically has no solution.
- A full-rank utility map is open near $0$, which gives a Pareto improving policy.

## Sources

- [Citanna, A., Kajii, A. and Villanacci, A. (1998). Constrained suboptimality in incomplete markets: a general approach and two applications. Economic Theory 11, 495-521.](https://doi.org/10.1007/s001990050199)

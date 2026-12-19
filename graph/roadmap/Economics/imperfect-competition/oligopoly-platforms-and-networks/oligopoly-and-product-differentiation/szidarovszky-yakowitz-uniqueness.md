# Szidarovszky-Yakowitz uniqueness of Cournot equilibrium

With concave decreasing inverse demand and convex costs, the capacity-constrained Cournot game has exactly one equilibrium. The proof reduces the $n$-dimensional fixed point to a single equation in total output.

**Setting.** Consider the capacity version of the Cournot game: firm $i$ chooses $q_i\in[0,L_i]$ with $L_i>0$, and let $L=\sum_iL_i$. Assume $P$ is twice continuously differentiable on $[0,L]$ with $P'<0$ and $P''\le 0$, and each $C_i$ is twice continuously differentiable on $[0,L_i]$ with $C_i'\ge 0$ and $C_i''\ge 0$.

**Theorem (Szidarovszky and Yakowitz 1977).** The Cournot game has exactly one Cournot equilibrium.

## Expansion

- Each payoff is strictly concave in own output, since its second derivative is $2P'+q_iP''-C_i''<0$.
- For each candidate total $s\in[0,L]$, define $q_i(s)$ as the unique solution in $[0,L_i]$ of the Kuhn-Tucker conditions for $P(s)+q_iP'(s)-C_i'(q_i)$; show $q_i(s)$ is continuous and nonincreasing in $s$.
- The map $s\mapsto\sum_iq_i(s)-s$ is continuous and strictly decreasing, nonnegative at $0$ and nonpositive at $L$, hence has exactly one root $s^*$.
- Profiles $(q_i(s^*))_i$ are exactly the Cournot equilibria, giving existence and uniqueness.

## Depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Proof depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Sources

- [Szidarovszky and Yakowitz (1977), A New Proof of the Existence and Uniqueness of the Cournot Equilibrium, International Economic Review 18](https://doi.org/10.2307/2525963)

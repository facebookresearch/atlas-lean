# Amir-Lambson effects of entry in Cournot markets

Amir and Lambson identify when entry into a symmetric Cournot market is quasi-competitive. If the slope of inverse demand is everywhere below the slope of marginal cost, every equilibrium is symmetric and extremal industry output rises with the number of firms.

**Setting.** Consider the symmetric Cournot game with $n$ firms, common cost $C$, and outputs in $[0,K]$ for some $K>0$. Assume $P$ and $C$ are twice continuously differentiable on $[0,nK]$ and $[0,K]$, $P$ is nonincreasing, and $C$ is nondecreasing.

**Theorem (Amir and Lambson 2000).** Suppose

$$
\Delta(Q,q)=P'(Q)-C''(q)<0\qquad\text{for all }0\le q\le K,\ q\le Q\le nK ,
$$

and for every number $n$ of firms to be compared, so that the smoothness and curvature assumptions hold on $[0,nK]$ for each of them.

Then for every $n\ge 1$ the set of Cournot equilibria is nonempty and every Cournot equilibrium is symmetric. Moreover, the industry outputs at the largest and smallest equilibria are nondecreasing in $n$, so the corresponding prices are nonincreasing in $n$.

## Expansion

- Rewrite each firm's problem in terms of total output $Q$ given rivals' total $Q_{-i}$; the condition $\Delta<0$ gives the transformed payoff strictly increasing differences in $(Q,Q_{-i})$.
- At a common candidate equilibrium total $Q$, the own-output marginal payoff $P(Q)+qP'(Q)-C'(q)$ is strictly decreasing in $q$ by the displayed hypothesis. If $q_i>q_j$, the former firm's marginal payoff must be nonnegative since it can reduce output, while the latter firm's must be nonpositive since it can increase output. Strict decrease contradicts these two necessary conditions, including at capacity boundaries.
- Tarski's fixed-point theorem on the induced map in total output gives extremal equilibria.
- Comparing the induced maps for $n$ and $n+1$ yields monotonicity of extremal industry output.

## Depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Proof depends on

- [n-firm Cournot game with general demand](cournot-game-general-demand.md)

## Sources

- [Amir and Lambson (2000), On the Effects of Entry in Cournot Markets, Review of Economic Studies 67](https://doi.org/10.1111/1467-937x.00129)

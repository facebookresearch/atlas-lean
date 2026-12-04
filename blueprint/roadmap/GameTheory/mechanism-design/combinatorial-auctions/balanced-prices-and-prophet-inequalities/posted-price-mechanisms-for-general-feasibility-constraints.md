# Posted-price mechanisms for general feasibility constraints

There are $n$ agents; agent $i$ has an outcome space $X_i$ with a null outcome, and $F \subseteq X = X_1 \times \dots \times X_n$ is a downward-closed set of feasible outcomes. Agent $i$'s valuation $v_i : X_i \to [0, 1]$ is drawn independently from a known distribution $D_i$, utilities are quasilinear, and the welfare of $x$ is $v(x) = \sum_i v_i(x_i)$; $\mathrm{OPT}(v, F)$ maximizes welfare over $F$. A *pricing rule* assigns to agent $i$ a price $p_i(x_i \mid y) \ge 0$ for outcome $x_i$ given the partial allocation $y$, infinite when $(x_i, y_{-i}) \notin F$. A *posted-price mechanism* approaches the agents in some order and lets each choose a utility-maximizing outcome at the current prices; it is truthful. A family $(F_x)_{x \in X}$ of sets of outcome profiles is *exchange compatible* if $(y_i, x_{-i}) \in F$ for all $y \in F_x$ and all $i$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Paul Dütting, Michal Feldman, Thomas Kesselheim and Brendan Lucier, "Prophet Inequalities Made Easy: Stochastic Optimization by Pricing Nonstochastic Inputs", SIAM Journal on Computing 49(3) (2020), 540–582, doi:10.1137/20M1323850, Section 2 and the start of Section 3 (pp. 547–548).

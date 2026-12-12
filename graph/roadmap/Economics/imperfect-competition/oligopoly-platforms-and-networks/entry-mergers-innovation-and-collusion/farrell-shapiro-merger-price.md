# Farrell-Shapiro mergers raise price absent synergies

In Cournot oligopoly with general demand and costs, a merger lowers the market price only if the merged firm's markup at the partners' combined output exceeds the sum of their premerger markups, so mergers that merely reallocate output between the partners always raise price.

**Setting.** Homogeneous-good Cournot oligopoly with twice differentiable inverse demand $P$ and costs $c_i$. Assume $P'(X)<0$ and $P'(X)+xP''(X)<0$ for $0\le x\le X$, and $c_i''(x)>P'(X)$ for all firms. Pre- and post-merger equilibria are unique. Firms 1 and 2 merge into a firm with cost $c_M$; premerger outputs are $\bar x_1,\bar x_2>0$, total output $\bar X$ and price $\bar p=P(\bar X)$.

**Theorem (Farrell and Shapiro 1990).** (a) The merger strictly lowers the equilibrium price if and only if

$$
\bar p-c_M'(\bar x_1+\bar x_2)>\big(\bar p-c_1'(\bar x_1)\big)+\big(\bar p-c_2'(\bar x_2)\big).
$$

(b) If $c_1,c_2$ are convex and the merger has no synergies, meaning

$$
c_M(x)=\min\{c_1(y_1)+c_2(y_2):y_1+y_2=x,\ y_1,y_2\ge 0\},
$$

then the merger strictly raises the equilibrium price.

## Depends on

- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)

## Proof depends on

- [Cournot game with general demand](../oligopoly-and-product-differentiation/cournot-game-general-demand.md)

## Expansion

- Under the curvature assumptions, outsiders' aggregate best response moves opposite to total output, so price falls iff the merged firm produces more than $\bar x_1+\bar x_2$ in the new equilibrium.
- That holds iff the merged firm's marginal profit at $(\bar X,\bar x_1+\bar x_2)$ is positive: $\bar p+P'(\bar X)(\bar x_1+\bar x_2)-c_M'>0$.
- Substitute the premerger first-order conditions $P'(\bar X)\bar x_i=c_i'(\bar x_i)-\bar p$ to obtain (a).
- For (b), an optimal split has some $y_i\ge\bar x_i$, so $c_M'\ge\min_i c_i'(\bar x_i)$; each premerger markup is $-P'(\bar X)\bar x_i>0$. The merged markup is at most the larger of the premerger markups, strictly below their sum. The merged best reply evaluated at $\bar X$ is then strictly below the combined old output, so the monotone aggregate-output equation has its new root strictly below $\bar X$ and price strictly rises.

## Sources

- Joseph Farrell and Carl Shapiro, Horizontal mergers: an equilibrium analysis, American Economic Review 80(1) (1990), 107-126. Related record: [Profitable horizontal mergers and welfare, in Applied Industrial Economics (Cambridge University Press, 1998), 340-367](https://doi.org/10.1017/cbo9780511522048.020)

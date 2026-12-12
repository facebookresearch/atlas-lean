# Rosen's existence and uniqueness theorem for concave n-person games

Rosen (1965) studied $n$-person games in which each player's payoff is concave in that player's own strategy and the players' choices are jointly restricted by a common convex constraint set. He proved that an equilibrium always exists and introduced diagonal strict concavity, a monotonicity condition on the weighted gradients of the payoffs that guarantees uniqueness of the equilibrium singled out by a given weighting.

## Setting

Player $i\in\lbrace 1,\dots,n\rbrace$ chooses $x_i\in\mathbb{R}^{m_i}$, and a profile is $x=(x_1,\dots,x_n)\in\mathbb{R}^m$ with $m=m_1+\cdots+m_n$. The profiles are restricted to a nonempty compact convex set $R\subseteq\mathbb{R}^m$. Write $\operatorname{pr}_j(R)\subseteq\mathbb{R}^{m_j}$ for the projection of $R$ onto the strategy coordinates of player $j$, and fix an open convex set $U\subseteq\mathbb{R}^m$ containing $\prod_{j=1}^n\operatorname{pr}_j(R)$. Player $i$ has payoff $\varphi_i\colon U\to\mathbb{R}$, continuous on $U$ and concave in $x_i$ on $U$ for each fixed $x_{-i}$. In particular $\varphi_i(y_i,x_{-i})$ is defined for all $x,y\in R$, even when $(y_i,x_{-i})\notin R$. A point $x^0\in R$ is an equilibrium point if, for every $i$,

$$
\varphi_i(x^0)=\max\lbrace\varphi_i(y_i,x^0_{-i}) : (y_i,x^0_{-i})\in R\rbrace .
$$

For the uniqueness part assume moreover that $R=\lbrace x : h_j(x)\ge 0,\quad j=1,\dots,k\rbrace$ for concave continuously differentiable functions $h_j$, that some $x$ satisfies $h_j(x)\gt 0$ for every $j$, and that each $\varphi_i$ is continuously differentiable in $x_i$ on $U$, which is a neighborhood of $R$. For a weight vector $r=(r_1,\dots,r_n)$ with every $r_i\gt 0$, the pseudogradient of $\sigma(x,r)=\sum_i r_i\varphi_i(x)$ is

$$
g(x,r)=\big(r_1\nabla_1\varphi_1(x),\dots,r_n\nabla_n\varphi_n(x)\big),
$$

where $\nabla_i$ is the gradient with respect to $x_i$. An equilibrium point $x^0$ is a normalized equilibrium point for $r$ if there is $u^0\in\mathbb{R}^k$ with $u^0\ge 0$ such that $u^0_jh_j(x^0)=0$ for every $j$ and, for every $i$, $r_i\nabla_i\varphi_i(x^0)+\sum_{j=1}^k u^0_j\nabla_i h_j(x^0)=0$; that is, the Lagrange multipliers of the players are $u^0/r_i$. The function $\sigma$ is diagonally strictly concave on $R$ for $r$ if, for all distinct $x^0,x^1\in R$,

$$
(x^1-x^0)^{\top}g(x^0,r)+(x^0-x^1)^{\top}g(x^1,r)\gt 0 .
$$

## Statement

1. **Existence.** Every such game has an equilibrium point.
2. **Normalized equilibria.** Under the uniqueness assumptions, for every $r$ with all $r_i\gt 0$ there is a normalized equilibrium point for $r$.
3. **Uniqueness.** If $\sigma(\cdot,r)$ is diagonally strictly concave on $R$ for some $r$ with all $r_i\gt 0$, then the normalized equilibrium point for that $r$ is unique.
4. **A sufficient condition.** If the $\varphi_i$ are twice continuously differentiable on $U$ and, for some $r$ with all $r_i\gt 0$, the symmetric matrix $G(x,r)+G(x,r)^{\top}$ is negative definite for every $x\in R$, where $G(x,r)$ is the Jacobian of $g(\cdot,r)$ with respect to $x$, then $\sigma(\cdot,r)$ is diagonally strictly concave on $R$.
5. **Uncoupled constraints.** If each constraint function $h_j$ depends on the strategy of a single player, so that $R$ is a product of the players' individual strategy sets, then every equilibrium point is a normalized equilibrium point for every $r$, and diagonal strict concavity for some $r$ implies that the game has exactly one equilibrium point.

## Depends on

- [Infinite and supermodular strategic games](infinite-and-supermodular-strategic-games.md)
- [Kakutani fixed point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)

## Proof depends on

- [Kakutani fixed point theorem](../../../Analysis/fixed-point-theory/kakutani-fixed-point-theorem/exists-mem-self.md)
- [Infinite and supermodular strategic games](infinite-and-supermodular-strategic-games.md)

## Expansion

- Existence: apply Kakutani's theorem to the correspondence sending $x\in R$ to the maximizers over $y\in R$ of $\rho(x,y)=\sum_i r_i\varphi_i(y_i,x_{-i})$, which is continuous and concave in $y$; a fixed point is an equilibrium point.
- Karush–Kuhn–Tucker conditions for a concave program under the Slater condition, applied to the maximization of $\rho(x^0,\cdot)$ over $R$, which produces the common multiplier vector of a normalized equilibrium.
- Uniqueness: for two normalized equilibrium points, add the two multiplier identities after taking inner products with $x^1-x^0$ and use concavity of the $h_j$ to contradict diagonal strict concavity.
- Sufficient condition: integrate $G$ along the segment from $x^0$ to $x^1$.

## Sources

- J. B. Rosen, "Existence and Uniqueness of Equilibrium Points for Concave $N$-Person Games", *Econometrica* 33(3):520–534, 1965, [doi:10.2307/1911749](https://doi.org/10.2307/1911749).

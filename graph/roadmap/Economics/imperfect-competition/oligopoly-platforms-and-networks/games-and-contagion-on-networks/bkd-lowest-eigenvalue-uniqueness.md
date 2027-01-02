# Bramoullé–Kranton–D'Amours lowest-eigenvalue condition

In network games with linear best replies and strategic substitutes of strength $\delta$, an equilibrium always exists, it is unique when $\delta$ times the absolute lowest eigenvalue of the network is below one, and stability is governed by the same eigenvalue on active players.

**Setting.** Let $G$ be the $0$–$1$ adjacency matrix of a simple undirected graph on $n\ge 2$ nodes with at least one link, so its lowest eigenvalue satisfies $\lambda_{\min}(G)<0$. Fix $\delta>0$. Player $i$ chooses $x_i\ge 0$ with best reply

$$
f_i(x)=\max\Big\{0,\ 1-\delta\sum_{j}g_{ij}x_j\Big\},
$$

which is the best reply of the linear-quadratic game with payoff $x_i-\tfrac12x_i^2-\delta\sum_j g_{ij}x_ix_j$. This game is a potential game with potential $\Phi(x)=\sum_i(x_i-\tfrac12x_i^2)-\tfrac{\delta}{2}x^{\top}Gx$. For a set $A$ of players, $G_A$ is the principal submatrix on $A$. An equilibrium $x$ is strict if $1-\delta\sum_j g_{ij}x_j<0$ for every inactive player $i$.

**Theorem (Bramoullé, Kranton and D'Amours 2014).**

1. A Nash equilibrium exists.
2. If $\delta\,|\lambda_{\min}(G)|<1$, the Nash equilibrium is unique, and it is asymptotically stable under the continuous best-reply dynamics $\dot x=f(x)-x$.
3. A strict equilibrium with active set $A$ is asymptotically stable under these dynamics if and only if $\delta\,|\lambda_{\min}(G_A)|<1$.

## Expansion

- Show that Nash equilibria are exactly the Kuhn–Tucker points of maximising $\Phi$ over $[0,\infty)^n$, and that $\Phi$ attains its maximum since $x^{\top}Gx\ge 0$ on the orthant.
- The Hessian of $\Phi$ is $-(I+\delta G)$, which is negative definite iff $1+\delta\lambda_{\min}(G)>0$; strict concavity gives a unique maximiser and hence a unique equilibrium.
- For a strict equilibrium, the best replies of inactive players stay $0$ nearby, so their coordinates decay at rate $1$ and the Jacobian is block triangular, with block $-I$ for them. Stability is therefore that of the linear system on $A$ with matrix $-(I+\delta G_A)$, which is equivalent to the eigenvalue condition.

## Depends on

- [Linear-quadratic network game](linear-quadratic-network-game.md)

## Proof depends on

- [Linear-quadratic network game](linear-quadratic-network-game.md)

## Sources

- Bramoullé, Y., Kranton, R. and D'Amours, M. (2014). Strategic interaction and networks. American Economic Review 104(3), 898–930. [doi:10.1257/aer.104.3.898](https://doi.org/10.1257/aer.104.3.898)

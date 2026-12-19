# Interior rest points of the replicator equation are Nash equilibria

Let $A$ be a real $n \times n$ payoff matrix and consider the replicator equation $\dot x_i = x_i\bigl((Ax)_i - x \cdot Ax\bigr)$ on the simplex $S_n$. Every [rest point](is-rest-point.md) $z$ in the interior of $S_n$ is a [symmetric Nash equilibrium](../stability-of-evolutionarily-stable-states/is-nash.md) of the game with payoff matrix $A$: since $z_i > 0$ for every $i$, all $(Az)_i$ equal $z \cdot Az$, so $y \cdot Az = z \cdot Az$ for every $y \in S_n$.

## Depends on

- [Rest point of the replicator equation](is-rest-point.md)
- [Symmetric Nash equilibrium of a matrix game](../stability-of-evolutionarily-stable-states/is-nash.md)

## Proof depends on

- [Pure-reply criterion for symmetric Nash equilibrium](../folk-theorem-of-evolutionary-game-theory/is-nash-iff-forall-pure-payoff-le.md)

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Section 2.3 (the rest points are the points $x \in S_n$ with $(Ax)_i = x^{\mathsf T}Ax$ for all $i$ in the support of $x$; "Trivially, every interior rest point is a Nash equilibrium").

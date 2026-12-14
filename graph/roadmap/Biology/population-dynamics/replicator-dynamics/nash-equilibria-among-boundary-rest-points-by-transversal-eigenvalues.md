# Nash equilibria among boundary rest points by transversal eigenvalues

Let $A$ be a real $n \times n$ payoff matrix and consider the replicator equation $\dot x_i = x_i\bigl((Ax)_i - x \cdot Ax\bigr)$ on the simplex $S_n$. Let $z$ be a [rest point](is-rest-point.md) and let $i$ be an index with $z_i = 0$. Then $(Az)_i - z \cdot Az$ is an eigenvalue of the [Jacobian](../stability-of-boundary-evolutionarily-stable-stra/replicator-jacobian.md) of the replicator equation at $z$ with an eigenvector transversal to the face $\{x_i = 0\}$. Consequently $z$ is a [symmetric Nash equilibrium](../stability-of-evolutionarily-stable-states/is-nash.md) of the game with payoff matrix $A$ if and only if all these transversal eigenvalues are nonpositive: $(Az)_i \le z \cdot Az$ for every $i$ with $z_i = 0$.

## Depends on

- [Rest point of the replicator equation](is-rest-point.md)
- [Replicator Jacobian](../stability-of-boundary-evolutionarily-stable-stra/replicator-jacobian.md)
- [Symmetric Nash equilibrium of a matrix game](../stability-of-evolutionarily-stable-states/is-nash.md)

## Proof depends on

- [Pure-reply criterion for symmetric Nash equilibrium](../folk-theorem-of-evolutionary-game-theory/is-nash-iff-forall-pure-payoff-le.md)

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, <https://doi.org/10.1090/S0273-0979-03-00988-1>, Section 2.3 ("At a boundary rest point $z$, the difference $(Az)_i - z^{\mathsf T}Az$ is an eigenvalue for the Jacobian of the replicator equation whose eigenvector is transversal to the face $z_i = 0$. Hence a rest point $z$ is a Nash equilibrium iff all its transversal eigenvalues are nonpositive.").

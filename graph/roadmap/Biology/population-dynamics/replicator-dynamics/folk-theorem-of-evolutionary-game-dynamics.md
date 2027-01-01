# Nash equilibria among the rest points of the replicator equation

Let $A$ be the real $n \times n$ payoff matrix of a symmetric game with $n \ge 1$ strategies.
On the simplex $S_n = \{x \in \mathbb{R}^n : x_i \ge 0\text{ for all }i,\ \sum_i x_i = 1\}$,
consider the replicator equation $\dot x = F(x)$ with $F_i(x) = x_i((Ax)_i - x\cdot Ax)$.
Let $z \in S_n$ be a rest point, meaning $F(z) = 0$. Call $z$ a Nash equilibrium if
$y\cdot Az \le z\cdot Az$ for every $y \in S_n$.

For each absent strategy $i$ ($z_i = 0$), the eigenvalue of the Jacobian $J = DF(z)$
transversal to the face $x_i = 0$ is $\lambda_i = (Az)_i - z\cdot Az$.
Here transversal means that $(Jv)_i = \lambda_i v_i$ for every $v \in \mathbb{R}^n$.
The rest point $z$ is a Nash equilibrium if and only if all these transversal eigenvalues
are nonpositive. Every interior rest point ($z_i > 0$ for all $i$) is a Nash equilibrium;
in this case the sign condition is vacuous.

## Related results

The four parts of the folk theorem of evolutionary game theory are stated as [Folk theorem (a)](../folk-theorem-of-evolutionary-game-theory/replicator-field-eq-zero.md), [(b)](../folk-theorem-of-evolutionary-game-theory/asymptotically-stable.md), [(c)](../folk-theorem-of-evolutionary-game-theory/is-nash-of-tendsto.md) and [(d)](../folk-theorem-of-evolutionary-game-theory/is-nash-of-is-lyapunov-stable.md) (Hofbauer and Sigmund 2003, Sec. 2.3).

For [rock–paper–scissors](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/rps-matrix.md) with positive losses and gains, see the [unique interior rest point](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/exists-unique-interior-rest-point.md),
[the criterion for asymptotic stability](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/zeeman-tfae.md),
[nonconvergence to the rest point from other interior states when $\det A \le 0$](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/not-tendsto-of-det-nonpos.md)
and the [boundary cycle when $\det A < 0$](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/omega-limit-heteroclinic-of-det-neg.md).

## Depends on

- [The probability simplex](../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/simplex.md)
- [Replicator vector field of a matrix game](../stability-of-boundary-evolutionarily-stable-stra/replicator-field.md)
- [Rest point of the replicator equation](is-rest-point.md)
- [Symmetric Nash equilibrium of a matrix game](../stability-of-evolutionarily-stable-states/is-nash.md)
- [Replicator Jacobian](../stability-of-boundary-evolutionarily-stable-stra/replicator-jacobian.md)

## Proof depends on

- [Mean fitness of a matrix game](../stability-of-evolutionarily-stable-states/mean-fitness-mul-vec.md)
- [Rest points equalize fitness on their support](is-rest-point-iff-eq-mean-fitness-on-sup.md)
- [Rest points in the interior are equalizers](is-rest-point-iff.md)
- [Pure-reply criterion for symmetric Nash equilibrium](../folk-theorem-of-evolutionary-game-theory/is-nash-iff-forall-pure-payoff-le.md)
- [Coordinates of the matrix replicator field](../stability-of-boundary-evolutionarily-stable-stra/replicator-field-apply.md)

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, Sec. 2.3. <https://doi.org/10.1090/S0273-0979-03-00988-1>

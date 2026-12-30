# Rock–paper–scissors replicator dynamics and the sign of det A

For the replicator equation on $S_3$ with the rock–scissors–paper matrix

$$A = \begin{pmatrix} 0 & -a_2 & b_3 \\ b_1 & 0 & -a_3 \\ -a_1 & b_2 & 0 \end{pmatrix}, \qquad a_i, b_i > 0,$$

there is a unique rest point $z$ in the interior of $S_3$, which is also the unique Nash equilibrium, and the following are equivalent: (a) $z$ is asymptotically stable; (b) every trajectory starting in the interior $\operatorname{int} S_3$ converges to $z$ (the vertices and edges of $S_3$ are invariant, so no stronger global statement holds); (c) $\det A > 0$; (d) $z\cdot Az > 0$. If $\det A = 0$, all interior orbits are closed orbits around $z$; if $\det A < 0$, every interior orbit other than $z$ has as $\omega$-limit the heteroclinic cycle formed by the three vertices and the edges joining them (Zeeman 1980; Hofbauer and Sigmund 2003, eq. (9) and Theorem 2). Expanding the determinant gives $\det A = b_1 b_2 b_3 - a_1 a_2 a_3$: stability holds exactly when the product of the gains exceeds the product of the losses.

## Depends on

- [Solution of the replicator equation](is-solution.md)
- [Rest point of the replicator equation](is-rest-point.md)
- [Symmetric Nash equilibrium of a matrix game](../stability-of-evolutionarily-stable-states/is-nash.md)
- [Rock–paper–scissors matrix](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/rps-matrix.md)
- [Interior of the simplex](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/in-interior.md)
- [Boundary of the simplex](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/in-boundary.md): the heteroclinic cycle.
- [Is Asymptotically Stable](../stability-of-boundary-evolutionarily-stable-stra/is-asymptotically-stable.md)
- [Limits along a time filter](../../../Dynamics/topological-symbolic-dynamics/actions-orbits-and-limit-sets/omega-limit-sets/limits-along-a-time-filter.md): the $\omega$-limit of an orbit.

## Proof depends on

- [Unique interior rest point](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/exists-unique-interior-rest-point.md)
- [Payoff at the rock–paper–scissors rest point](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/payoff-of-is-rest-point.md)
- [Rest points equalize fitness on their support](is-rest-point-iff-eq-mean-fitness-on-sup.md)
- [Pure-reply criterion for symmetric Nash equilibrium](../folk-theorem-of-evolutionary-game-theory/is-nash-iff-forall-pure-payoff-le.md)
- [Zeeman's equivalences](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/zeeman-tfae.md)
- [Global attraction in the rock–paper–scissors game when `det A > 0`](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/tendsto-of-det-pos.md)
- [No convergence to the rock–paper–scissors rest point when `det A ≤ 0`](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/not-tendsto-of-det-nonpos.md)
- [Global forward existence for matrix games](../stability-of-evolutionarily-stable-states/exists-is-solution-mul-vec.md)
- [Present strategies stay present](pos-of-pos.md)
- [Invariance of the faces of the simplex](eq-zero-of-eq-zero.md)
- [Invariance of the simplex (Hofbauer–Sigmund 1998, §7.1)](mem-simplex.md)
- [Reweighted relative entropy of the rock–paper–scissors game](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/lyapunov-function.md)
- [Rate of change of the rock–paper–scissors reweighted relative entropy](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/has-deriv-at-lyapunov-function.md)
- [Closed orbits when `det A = 0`](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/periodic-of-det-eq-zero.md)
- [Convergence to the heteroclinic cycle when `det A < 0`](../evolutionary-games-graphs-and-within-host-models/evolutionary-dynamics-and-games/rock-paper-scissors/omega-limit-heteroclinic-of-det-neg.md)

## Sources

- J. Hofbauer and K. Sigmund, Evolutionary game dynamics, Bull. Amer. Math. Soc. 40 (2003), 479–519, Sec. 2.4, eq. (9) and Theorem 2. <https://doi.org/10.1090/S0273-0979-03-00988-1>
- Original result: E. C. Zeeman, Population dynamics from game theory, in *Global Theory of Dynamical Systems*, Lecture Notes in Math. 819, Springer, 1980, 471–497. <https://doi.org/10.1007/bfb0087009> Theorem 2 of Hofbauer and Sigmund (2003) is attributed there to this paper.

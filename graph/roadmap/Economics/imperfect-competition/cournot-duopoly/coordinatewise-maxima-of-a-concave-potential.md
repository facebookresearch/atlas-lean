# Coordinatewise maxima of a concave potential

Let finitely many players, whose indices have decidable equality, have convex strategy sets $S_i \subseteq \mathbb{R}$ (nonemptiness of $S_i$ is already witnessed by the profile $x \in S$; dropping the explicit hypothesis is derived here), with profile space $S = \prod_i S_i$. Each player maximizes a payoff $u_i \colon S \to \mathbb{R}$. Suppose $\Phi \colon S \to \mathbb{R}$ is concave on $S$, is the restriction to $S$ of a continuously differentiable function on an open set containing $S$, and is an exact potential for these payoffs: for every profile $x$, player $i$, and $y_i \in S_i$,

$$
u_i(y_i, x_{-i}) - u_i(x) = \Phi(y_i, x_{-i}) - \Phi(x),
$$

where $(y_i, x_{-i})$ replaces just the $i$-th coordinate of $x$. Then a profile $x \in S$ is a pure Nash equilibrium if and only if $\Phi(x) \ge \Phi(y)$ for every $y \in S$.

## Expansion

Statement prerequisites:

- [Exact potential](../../../GameTheory/noncooperative-games/potential-games/is-exact-potential.md) (with payoffs and potential negated for the cost convention).
- [Pure Nash equilibrium](../../../GameTheory/noncooperative-games/potential-games/is-pure-nash.md) (with costs equal to negative payoffs).

Proof prerequisites:

- [Optimality criterion for convex problems](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/first-order-conditions-for-convexity/is-min-on-iff-forall-fderiv-nonneg.md), applied to $-\Phi$ on the product and on each coordinate slice.

## Sources

- D. Monderer and L. S. Shapley, [*Potential Games*](https://www.tau.ac.il/~mansour/sem-game-02-03/monderer-potential-96.pdf), Games and Economic Behavior 14 (1996), 124–143, §2, equation (2.2) with weights one and Lemma 2.1: the exact potential and the equivalence of unilateral payoff and potential optimality.
- S. Boyd and L. Vandenberghe, [*Convex Optimization*](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge University Press (2004), §4.2.3, equations (4.20)–(4.21): the supporting inequality and the first-order criterion for $-\Phi$.
- P. Tseng, [*Convergence of a Block Coordinate Descent Method for Nondifferentiable Minimization*](https://www.mit.edu/~dimitrib/PTseng/papers/archive/bcr_jota.pdf), Journal of Optimization Theory and Applications 109 (2001), 475–494, §3, equations (4)–(5) and Lemma 3.1: the coordinatewise optimality to stationarity step for a differentiable objective with separable constraints.
- M. Yildiz, *Potential Games*, lecture slides for 14.126 Game Theory, MIT OpenCourseWare, Spring 2024, [PDF](https://ocw.mit.edu/courses/14.126-game-theory-spring-2024/mit14_126_s24_lecture_slides_potential_games.pdf), slide 14, Theorem (for a concave, continuously differentiable potential on convex strategy sets, the correlated equilibria are the distributions on its maximizers), for point masses, and slide 5, Proposition, part 2.

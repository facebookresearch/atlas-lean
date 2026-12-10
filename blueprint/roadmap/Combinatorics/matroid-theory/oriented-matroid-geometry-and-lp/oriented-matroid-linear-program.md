# Oriented-matroid linear program

An oriented-matroid linear program $(M, g, f)$ is a finite oriented matroid on $E = \tilde{E} \sqcup \{g, f\}$ with distinguished right-hand-side element $g$ and objective element $f$, abstracting primal/dual feasibility, unboundedness rays, and complementary optimal pairs purely in terms of signed circuits and cocircuits.

Let $M = (E, \mathcal{C})$ be a finite [oriented matroid](../oriented-matroid-axioms-and-duality/signed-circuit-axioms.md) with [exact dual](../oriented-matroid-axioms-and-duality/exact-dual-oriented-matroid.md) $M^* = (E, \mathcal{C}^*)$, and let $g, f \in E$ be two distinct distinguished elements, writing $\tilde{E} := E \setminus \{g, f\}$. The triple $(M, g, f)$ is called an **oriented-matroid linear program** (in Bland's circuit-primal formulation), with dual program $(M^*, f, g)$:

- **Primal feasible solution:** a signed circuit $X \in \mathcal{C}$ satisfying $X(g) = +$ and $X(e) \in \{0, +\}$ for all $e \in \tilde{E}$.
- **Primal unboundedness ray (dual infeasibility certificate):** a signed circuit $Z \in \mathcal{C}$ satisfying $Z(g) = 0$, $Z(f) = +$, and $Z(e) \in \{0, +\}$ for all $e \in \tilde{E}$.
- **Dual feasible solution:** a signed cocircuit $Y \in \mathcal{C}^*$ satisfying $Y(f) = +$ and $Y(e) \in \{0, +\}$ for all $e \in \tilde{E}$.
- **Primal infeasibility certificate (dual unboundedness ray):** a signed cocircuit $W \in \mathcal{C}^*$ satisfying $W(f) = 0$, $W(g) = +$, and $W(e) \in \{0, +\}$ for all $e \in \tilde{E}$.
- **Optimal complementary pair:** a pair $(X, Y) \in \mathcal{C} \times \mathcal{C}^*$ such that $X$ is primal feasible, $Y$ is dual feasible, and complementary slackness holds on $\tilde{E}$, meaning $X^+ \cap Y^+ \cap \tilde{E} = \emptyset$ (equivalently $X(e)\,Y(e) = 0$ for all $e \in \tilde{E}$).

A basis $B$ of $\underline{M}$ is **admissible** (or a **tableau basis**) if $f \in B$ and $g \notin B$; because $(M / f)^* = M^* \setminus f$, such a basis exists if and only if $f$ is not a loop of $M$ and $g$ is not a coloop of $M$. For an admissible basis $B$, its fundamental circuit $X = C(B, g)$ (oriented with $X(g) = +$) and fundamental cocircuit $Y = C^*(B, f)$ (oriented with $Y(f) = +$) automatically satisfy $X(e)Y(e) = 0$ for all $e \in \tilde{E}$; thus $B$ is **optimal** if $X|_{\tilde{E}} \ge 0$ and $Y|_{\tilde{E}} \ge 0$. In a real standard-form LP $\max\{c^\top x : Ax = b,\; x \ge 0\}$, taking $M$ to be the oriented matroid of columns of

$$
\begin{pmatrix} A & -b & 0 \\ -c^\top & 0 & 1 \end{pmatrix}
$$

indexed by $(\tilde{E}, g, f)$ recovers classical primal/dual feasibility, unbounded rays, and complementary optimality.

## Depends on

- [Signed-circuit axioms for finite oriented matroids](../oriented-matroid-axioms-and-duality/signed-circuit-axioms.md)
- [Exact dual of a finite oriented matroid](../oriented-matroid-axioms-and-duality/exact-dual-oriented-matroid.md)

## Proof depends on

None.

## Sources

- Robert G. Bland, "A combinatorial abstraction of linear programming", *Journal of Combinatorial Theory, Series B* 23(1) (1977), 33–57, §3, <https://doi.org/10.1016/0095-8956(77)90055-7>.
- Anders Björner, Michel Las Vergnas, Bernd Sturmfels, Neil White, and Günter M. Ziegler, *Oriented Matroids*, 2nd ed., Encyclopedia of Mathematics and Its Applications 46, Cambridge University Press, 1999, §10.1, Definition 10.1.1, <https://doi.org/10.1017/CBO9780511586507>.
- Michael J. Todd, "Linear and quadratic programming in oriented matroids", *Journal of Combinatorial Theory, Series B* 39(2) (1985), 105–133, §2, <https://doi.org/10.1016/0095-8956(85)90042-5>.

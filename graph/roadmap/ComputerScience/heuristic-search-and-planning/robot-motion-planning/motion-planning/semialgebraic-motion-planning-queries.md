# Semi-algebraic motion planning queries

In a workspace $W=\mathbb R^2$ or $\mathbb R^3$, take an obstacle set $O$ and a rigid robot
or a finite collection of links. The obstacles and robot parts are solids described by finite
unions and intersections of sets $\{w\in W:f(w)\le 0\}$ for real polynomials $f$.
The allowed transformations of the robot specify its configuration space $C$.

At configuration $q\in C$, write $A_i(q)$ for the region occupied by part $i$. A rigid robot
has just one part. Specify the pairs of distinct links forbidden to meet. The obstacle region
$C_{\mathrm{obs}}$ consists of configurations where some $A_i(q)$ meets $O$ or the two parts
of some forbidden pair meet. Contact counts as intersection.

For an algebraic instance, use coordinates $C\subseteq\mathbb R^N$ with rational polynomial
constraints on the admissible coordinates. A quantifier-free rational polynomial predicate
$\varphi$ describes the obstacle region in these coordinates:

$$
q\in C_{\mathrm{obs}}\quad\Longleftrightarrow\quad \varphi(q)\qquad(q\in C).
$$

A query specifies an initial configuration $q_I$ and a goal $q_G$, both in
$C_{\mathrm{free}}=C\setminus C_{\mathrm{obs}}$. The decision question is whether the path
problem with this free set and these endpoints is solvable.

## Depends on

- [Is Semialgebraic](../../../../AlgebraicGeometry/varieties-and-projective-geometry/real-algebraic-geometry/semialgebraic-sets/is-semialgebraic.md)
- [Configuration-space obstacle region](../configuration-spaces-for-motion-planning/c-obs.md)
- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md)
- [Rational polynomial predicates for motion planning](rational-polynomial-predicates.md)
- [Path Problem](../configuration-spaces-for-motion-planning/path-problem.md)
- [Solvable path problem](../configuration-spaces-for-motion-planning/solvable.md)

## Proof depends on

None.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [§3.1.2, pp. 87–89, (3.10) and (3.13)](https://lavalle.pl/planning/ch3.pdf) for the solids and
  [§4.3.1, pp. 156–158, (4.34)–(4.36) and Formulation 4.1](https://lavalle.pl/planning/ch4.pdf)
  for collisions and the query pair.
- The same book, [§6.4.1, pp. 282–285, and §6.5.1, pp. 299–300, 302](https://lavalle.pl/planning/ch6.pdf)
  for the rational polynomial description and the path-existence question.
- Page numbers are those of the author's free online version of the book
  (<https://lavalle.pl/planning/>, read 19 December 2026); the printed edition was not
  checked (not read; unverified).

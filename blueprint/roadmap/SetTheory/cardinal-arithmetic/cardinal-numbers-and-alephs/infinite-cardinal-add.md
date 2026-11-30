# The sum of two cardinals, one of them infinite, is their maximum

Let $\kappa$ be an infinite cardinal and $\lambda$ any cardinal, finite or infinite. Then $\kappa + \lambda = \max(\kappa, \lambda)$. Mathlib states: for cardinals $a$ and $b$ with $\aleph_0 \le a$, $a + b = \max(a, b)$, where the sum of the cardinals of types $\alpha$ and $\beta$ is the cardinal of their disjoint union.

## Sources

- Peter Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, §13, Theorem 111 c) (κ + λ = max(κ, λ) for an infinite cardinal κ and any cardinal λ). <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §15.2, Theorem 15.11 (for infinite cardinals, sum and product both equal the maximum). <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the sum of an infinite cardinal and any cardinal: `Cardinal.add_eq_max`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Arithmetic.lean#L247-L249.

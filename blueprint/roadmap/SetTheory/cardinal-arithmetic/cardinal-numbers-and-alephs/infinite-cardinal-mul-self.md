# An infinite cardinal is equal to its square

For every infinite cardinal $\kappa$, $\kappa \cdot \kappa = \kappa$; equivalently, every infinite set $X$ is equinumerous with $X \times X$. For an infinite ordinal $\alpha$, the canonical well-ordering of pairs of ordinals gives a bijection between $\alpha \times \alpha$ and $\alpha$; the statement for arbitrary infinite sets uses the axiom of choice. Mathlib states: for every cardinal $c$ with $\aleph_0 \le c$, $c \cdot c = c$, where the product of the cardinals of types $\alpha$ and $\beta$ is the cardinal of $\alpha \times \beta$.

## Sources

- Jonathan Pila, *B1.2 Set Theory*, lecture notes, Mathematical Institute, University of Oxford, Michaelmas Term 2022, §16, Theorem 16.9 (X × X ∼ X for infinite X, proved with Zorn's lemma). <https://courses.maths.ox.ac.uk/pluginfile.php/30839/mod_resource/content/1/SetTheoryMT22.pdf>
- Tim Button, *Set Theory: An Open Introduction*, Open Logic Project, Fall 2021 edition, §15.2, Lemma 15.10 (α ≈ α × α for every infinite ordinal α) and Theorem 15.11. <https://builds.openlogicproject.org/courses/set-theory/settheory-screen.pdf>
- Peter Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, §13, Lemma 110 (the Gödel pairing function maps ℵ_α × ℵ_α bijectively onto ℵ_α) and Theorem 111 a). <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the equation c · c = c for infinite cardinals: `Cardinal.mul_eq_self`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/SetTheory/Cardinal/Arithmetic.lean#L41-L42.

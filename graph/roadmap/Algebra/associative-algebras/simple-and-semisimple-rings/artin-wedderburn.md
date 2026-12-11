# Artin–Wedderburn decomposition of a semisimple algebra

Let $K$ be a commutative semiring with identity and $A$ an associative unital
$K$-algebra whose underlying ring is semisimple. There exist a nonnegative integer
$r$, positive integers $n_1,\ldots,n_r$, and division rings $D_1,\ldots,D_r$, each
with a $K$-algebra structure, such that there is a $K$-algebra isomorphism

$$
A\ \cong\ \prod_{j=1}^{r} M_{n_j}(D_j).
$$

The scalar action on each factor comes from its division ring. The list of factors may
be empty, in which case the product is the zero ring. No finite-dimensionality over $K$
is required.

## Sources

- Rutgers, [*Mathematics 552, Algebra II*](https://sites.math.rutgers.edu/~tunnell/courses/552/552-sp21/AWnew.pdf), Spring 2021, §1.1, p. 1, and §1.5, pp. 3–4 (nonzero rings, ring isomorphism).
- Sarah J. Witherspoon, [*Math 662: Brief Course Notes*](https://people.tamu.edu/~sjw/Math662_Notes_21March2025.pdf), version of March 21, 2025, Theorem 5.1, p. 11 (the ring isomorphism for a nonzero unital ring).
- J. S. Milne, [*Class Field Theory*](https://www.jmilne.org/math/CourseNotes/CFT.pdf), v4.03, Chapter IV, Theorems 1.17 and 5.4, pp. 124–125 and 142 (over a field, 5.4 gives simple factors and 1.17 describes each finite-dimensional simple factor).
- Pinned formal statement: [IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/SimpleModule/WedderburnArtin.lean#L197 "IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing").

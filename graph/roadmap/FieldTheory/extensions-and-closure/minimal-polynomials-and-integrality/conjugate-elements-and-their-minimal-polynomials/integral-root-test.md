# Testing conjugacy by evaluating one minimal polynomial

Let $K$ be a field and let $A$ be a unital associative $K$-algebra that is nonzero and has no zero divisors. Let $x,y\in A$ and suppose $x$ is integral over $K$. If $m_x\in K[X]$ denotes the minimal polynomial of $x$, then

$$x\sim_K y\quad\Longleftrightarrow\quad m_x(y)=0.$$

On the left, conjugacy means equality of the minimal polynomials over $K$; on the right the coefficients act through the structure map to $A$. No separate integrality hypothesis on $y$ or commutativity hypothesis on $A$ is imposed.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.14, p. 39 (Galois as defined in 3.9, p. 37), for the identification of conjugates with roots in a finite Galois field extension. The pinned equivalence uses the stated domain and integrality hypotheses instead.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isConjRoot_iff_aeval_eq_zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/IsConjRoot.lean#L153 "isConjRoot_iff_aeval_eq_zero").

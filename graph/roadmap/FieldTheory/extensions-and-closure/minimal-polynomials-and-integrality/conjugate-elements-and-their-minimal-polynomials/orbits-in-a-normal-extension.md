# Conjugacy and automorphism orbits in a normal extension

Let $L/K$ be a normal field extension: it is algebraic, and the minimal polynomial of each element of $L$ splits over $L$. For $x,y\in L$,

$$m_x=m_y\quad\Longleftrightarrow\quad\text{there is a }K\text{-automorphism }\sigma:L\to L\text{ with }\sigma(y)=x.$$

Here $m_x$ and $m_y$ are the minimal polynomials over $K$. No separability or finite-degree assumption on $L/K$ is needed.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.14, p. 39 (Galois as defined in 3.9, p. 37), for the orbit description under the book’s finite Galois hypothesis. Normality alone is the assumption of the pinned field-extension result.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [isConjRoot_iff_exists_algEquiv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/IsConjRoot.lean#L195 "isConjRoot_iff_exists_algEquiv").

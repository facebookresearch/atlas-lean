# Factoring the minimal polynomial over a conjugate class

Let $L/K$ be a normal and separable field extension, and let $c$ be a conjugate-root class whose carrier $S_c\subseteq L$ is given as a finite set. Write $m_c$ for its minimal polynomial over $K$ and $m_{c,L}$ for the image of that polynomial under the coefficient map $K[X]\to L[X]$. In $L[X]$ one has

$$m_{c,L}(X)=\prod_{a\in S_c}(X-a).$$

The product is indexed by the distinct elements in the class, not by all automorphisms of $L/K$. No finite-degree assumption on the whole extension is made.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Remark 3.14, p. 39 (Galois as defined in 3.9, p. 37), for the product over the distinct conjugates in a finite Galois extension. The pinned theorem assumes normality and separability and uses a finite carrier for the particular class.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [ConjRootClass.minpoly.map_eq_prod](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Minpoly/ConjRootClass.lean#L196 "ConjRootClass.minpoly.map_eq_prod").

# Exchanging two transcendental elements in an algebraic relation

Let $R\to A\xrightarrow{j} B$ be a tower of commutative rings with identity, with the structure map $R\to B$ equal to the composite. Suppose $x\in A$ and $y\in B$ are each transcendental over $R$ in their respective algebras. If $y$ is algebraic over the generated subalgebra $R[x]\subseteq A$, using $j$ to evaluate coefficients in $B$, then $j(x)$ is algebraic over $R[y]\subseteq B$.

Algebraicity here means that a nonzero polynomial over the indicated subalgebra vanishes at the element. Its leading coefficient need not be one. The assertion does not require $j$ to be injective.

## Sources

- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), version 5.10 (September 2022), §9, Lemmas 9.3 and 9.6, pp. 114–115: in a field extension one can take polynomial relations with coefficients in the generated ring and exchange the dependent elements. The pinned implication uses a tower of commutative rings and takes the image of the lower element in the upper ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsAlgebraic.adjoin_singleton](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Adjoin/Polynomial/Bivariate.lean#L68 "IsAlgebraic.adjoin_singleton").

# A tropical product with adjoined infinity detects a zero factor

Let $A$ be a commutative additive monoid. Adjoin a new element $\infty$, distinct from every member of $A$, and extend addition so that either summand equal to $\infty$ makes the result $\infty$. In the tropical copy of this enlarged set, write $\odot$ for the product coming from that extended addition and $\mathbf 0$ for the copy of $\infty$. For any two elements $x,y$,

$$x\odot y=\mathbf 0\quad\Longleftrightarrow\quad x=\mathbf 0\ \text{or}\ y=\mathbf 0.$$

The assertion uses a *newly adjoined* infinity, not just a chosen element of an existing monoid. It does not require a linear order on $A$.

## Sources

- D. Speyer and B. Sturmfels, [*Tropical Mathematics*](https://arxiv.org/pdf/math/0408099v1), arXiv:math/0408099v1 (7 August 2004), §1, pp. 1–2, the extended real carrier, ordinary addition underlying the tropical product, and infinity as tropical zero. The pinned equivalence is for an adjoined infinity over any commutative additive monoid.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MinTropical.mul_eq_zero_iff](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Tropical/Basic.lean#L596 "MinTropical.mul_eq_zero_iff").

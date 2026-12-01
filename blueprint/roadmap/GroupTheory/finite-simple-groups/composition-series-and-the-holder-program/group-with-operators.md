# Group with operators

Let $A$ be a monoid and $G$ a monoid, for instance a group. An action of $A$ on $G$ *by multiplicative endomorphisms* is a monoid action $A \times G \to G$, $(\alpha, x) \mapsto {}^\alpha x$, with ${}^\alpha 1 = 1$ and ${}^\alpha(xy) = {}^\alpha x \, {}^\alpha y$ for all $\alpha \in A$ and $x, y \in G$. When $A$ and $G$ are groups, a group $G$ with such an action of $A$ is called an *$A$-group*, or a *group with operators* $A$.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, "Groups with operators", p. 96.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`MulDistribMulAction`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Group/Action/Defs.lean#L626 "MulDistribMulAction").

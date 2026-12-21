# The image of an adjunction under a pseudofunctor

Let $P:B\to C$ be a pseudofunctor between bicategories. Write $f;g$ for composition in travel order, $I_a:P(1_a)\cong 1_{Pa}$ for the identity comparison, and $M_{f,g}:P(f;g)\cong Pf;Pg$ for the composition comparison. Suppose $f:a\to b$ is left adjoint to $g:b\to a$, with unit $\eta:1_a\Rightarrow f;g$ and counit $\varepsilon:g;f\Rightarrow 1_b$ satisfying both triangle equations.

The image adjunction $Pf\dashv Pg$ has unit and counit given by the following pastings, read from left to right:

$$
1_{Pa}\xrightarrow{I_a^{-1}} P(1_a)
\xrightarrow{P\eta} P(f;g)\xrightarrow{M_{f,g}} Pf;Pg,
$$

$$
Pg;Pf\xrightarrow{M_{g,f}^{-1}} P(g;f)
\xrightarrow{P\varepsilon} P(1_b)\xrightarrow{I_b}1_{Pb}.
$$

These satisfy the triangles on $Pf$ and $Pg$ with the associators and unitors of $C$.

## References

- [CategoryTheory.Pseudofunctor.mapAdjunction](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L376-L380 "CategoryTheory.Pseudofunctor.mapAdjunction"), Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

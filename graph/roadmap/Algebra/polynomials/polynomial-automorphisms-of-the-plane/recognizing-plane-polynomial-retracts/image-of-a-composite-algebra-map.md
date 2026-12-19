# Image containment for a composite of algebra maps

Let $R$ be a commutative semiring with identity. Let $A,B,C$ be semirings with identity and $R$-algebra structures, not necessarily commutative. For $R$-algebra homomorphisms $f:A\to B$ and $g:B\to C$, their images satisfy

$$
\operatorname{im}(g\circ f)\subseteq\operatorname{im}(g)
$$

as $R$-subalgebras of $C$.

## Sources

- Mathlib: [AlgHom.range_comp_le_range](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Algebra/Subalgebra/Basic.lean#L558 "AlgHom.range_comp_le_range").

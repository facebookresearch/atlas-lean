# Word reversal identifies a free algebra with its opposite

Let $R$ be a commutative semiring with identity, let $X$ be a set, and put $F=R\langle X\rangle$. Write $F^{\mathrm{op}}$ for the algebra with the same addition and scalars as $F$ but with multiplication in the reverse order, and $\operatorname{op}(u)$ for $u$ viewed in that algebra. Word reversal induces an $R$-algebra isomorphism

$$F\longrightarrow F^{\mathrm{op}},\qquad u\longmapsto\operatorname{op}(u^*).$$

Multiplication is preserved into this target: the underlying reversal satisfies $(uv)^*=v^*u^*$ in $F$. The coefficient map is preserved without twisting the $R$-action.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [FreeAlgebra.starHom](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Star/Free.lean#L74 "FreeAlgebra.starHom").

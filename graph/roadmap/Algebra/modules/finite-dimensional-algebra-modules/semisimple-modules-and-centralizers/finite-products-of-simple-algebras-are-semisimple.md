# Finite products of simple algebras are semisimple

Let $F$ be a [field](../../../rings-and-fields/field.md), let $r\ge1$ be an integer, and let $A_1,\ldots,A_r$ be [associative rings with identity](../../../rings-and-fields/ring-with-identity.md) containing $F$ in their centres and [finite-dimensional over $F$](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md). Suppose that each $A_i$ is [simple](../../../associative-algebras/simple-and-semisimple-rings/simple-ring.md). Set $A=\prod_{i=1}^{r}A_i$. Then $A$ is semisimple: every left [$A$-module](../../module.md) of finite dimension over $F$, including the zero module, is isomorphic to a direct sum of [simple left $A$-modules](../../simple-module.md), allowing the empty direct sum.

## Depends on

- [Field](../../../rings-and-fields/field.md)
- [Ring with identity](../../../rings-and-fields/ring-with-identity.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Simplicity of a ring and its two-sided ideals](../../../associative-algebras/simple-and-semisimple-rings/simple-ring.md)
- [Module over a semiring](../../module.md)
- [Simple module over a ring](../../simple-module.md)

## Proof depends on

None.

## Expansion

1. Prove that every simple $F$-algebra is semisimple (Proposition 7.26, p. 111).
2. Prove that every $A$-module is a quotient of a direct sum of copies of the left regular module ${}_A A$ (p. 108).
3. Prove that the minimal left ideals of each simple factor, regarded inside $A$, are simple $A$-submodules whose sum is ${}_A A$ (Example 7.33, p. 112).
4. Prove the passage from this sum to semisimplicity of the regular module and its module quotients used in Example 7.33, p. 112.

## Sources

Source: J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), version 4.01, Chapter 7, conventions on p. 101, definitions of simple and semisimple algebras and the regular-module quotient assertion on p. 108, Proposition 7.26, p. 111, and Example 7.33, p. 112.

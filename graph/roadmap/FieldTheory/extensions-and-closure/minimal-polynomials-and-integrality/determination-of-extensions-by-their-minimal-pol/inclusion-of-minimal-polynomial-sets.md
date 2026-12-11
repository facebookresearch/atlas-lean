# Inclusion of minimal-polynomial sets gives an embedding

Let $E$ and $K$ be extension fields of the same field $F$, with $E/F$ algebraic. For an extension $L/F$, let $M_F(L)$ consist of the values $m_{a,F}$ for all $a\in L$. Here $m_{a,F}$ is the monic minimal polynomial over $F$ when $a$ is algebraic, and is taken to be the zero polynomial when $a$ is transcendental. If $M_F(E)\subseteq M_F(K)$, there exists an $F$-embedding $E\longrightarrow K$. This test asks only which polynomials occur, not how many elements have any given minimal polynomial. Algebraicity of $K/F$ is not required.

## Related results

- [Minimal polynomial of an algebraic element](https://github.com/facebookresearch/atlas-lean/blob/33900095615ee78442919b7774dc3a915ca5a72c/graph/roadmap/FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/minimal-polynomial.md)

## Sources

- D. R. Hirschfeldt, K. Kramer, R. Miller and A. Shlapentokh, [*Categoricity Properties for Computable Algebraic Fields*](https://arxiv.org/pdf/1111.1211v2), arXiv:1111.1211v2 (1 July 2014), Corollary 2.7 and proof of Corollary 2.8, pp. 7–8, for matching the minimal polynomial of a generator in the target over the prime subfield. The declaration uses inclusion of ranges over any base field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.nonempty_algHom_of_range_minpoly_subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Isaacs.lean#L82 "Field.nonempty_algHom_of_range_minpoly_subset").

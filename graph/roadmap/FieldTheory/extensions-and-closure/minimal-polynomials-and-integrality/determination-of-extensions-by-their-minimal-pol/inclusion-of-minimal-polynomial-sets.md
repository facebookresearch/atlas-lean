# Inclusion of minimal-polynomial sets gives an embedding

Let $E$ and $K$ be extension fields of the same field $F$, with $E/F$ algebraic. For an extension $L/F$, let $M_F(L)$ consist of the values $m_{a,F}$ for all $a\in L$. Here $m_{a,F}$ is the monic minimal polynomial over $F$ when $a$ is algebraic, and is taken to be the zero polynomial when $a$ is transcendental. If $M_F(E)\subseteq M_F(K)$, there exists an $F$-embedding $E\longrightarrow K$. This test asks only which polynomials occur, not how many elements have any given minimal polynomial. Algebraicity of $K/F$ is not required.

## Related results

- [Minimal polynomial of an algebraic element](../../algebraic-extensions-and-degree/minimal-polynomial.md)

## Sources

- The mathlib Community, `Mathlib/FieldTheory/Isaacs.lean` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, module introduction and bibliography: the general result follows the reference I. M. Isaacs, *Roots of Polynomials in Algebraic Extensions of Fields*, *Amer. Math. Monthly* **87** (1980), 543–544 (not read; unverified).

- D. R. Hirschfeldt, K. Kramer, R. Miller and A. Shlapentokh, [*Categoricity Properties for Computable Algebraic Fields*](https://arxiv.org/pdf/1111.1211v2), *Trans. Amer. Math. Soc.* **367** (2015), no. 6, 3955–3980; locators in arXiv:1111.1211v2 (1 July 2014), Corollary 2.7 and proof of Corollary 2.8, pp. 7–8, for matching the minimal polynomial of a generator in the target over the prime subfield. The declaration uses inclusion of ranges over any base field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.nonempty_algHom_of_range_minpoly_subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Isaacs.lean#L82 "Field.nonempty_algHom_of_range_minpoly_subset").

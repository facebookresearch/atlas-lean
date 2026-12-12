# An algebraic extension is determined by its set of minimal polynomials

Let $E$ and $K$ be extension fields of the same field $F$, with $E/F$ algebraic. For an extension $L/F$, let $M_F(L)$ consist of the values $m_{a,F}$ for all $a\in L$. Here $m_{a,F}$ is the monic minimal polynomial over $F$ when $a$ is algebraic, and is taken to be the zero polynomial when $a$ is transcendental. If $M_F(E)=M_F(K)$ as subsets of $F[X]$, then there is an isomorphism of fields $E\cong K$ fixing $F$. Algebraicity of $K/F$ need not be an additional hypothesis: the range is taken on **all** elements of $K$, with the stated convention, whereas zero is absent from $M_F(E)$.

## Sources

- D. R. Hirschfeldt, K. Kramer, R. Miller and A. Shlapentokh, [*Categoricity Properties for Computable Algebraic Fields*](https://arxiv.org/pdf/1111.1211v2), arXiv:1111.1211v2 (1 July 2014), Corollaries 2.7–2.8 and the proof on pp. 7–8, for detecting isomorphism using roots over the prime subfield of algebraic fields. The pinned statement compares minimal-polynomial ranges over an arbitrary base and assumes algebraicity only on the first side.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.nonempty_algEquiv_of_range_minpoly_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Isaacs.lean#L87 "Field.nonempty_algEquiv_of_range_minpoly_eq").

# An algebraic extension is determined by its set of minimal polynomials

Let $E$ and $K$ be extension fields of the same field $F$, with $E/F$ algebraic. For an extension $L/F$, let $M_F(L)$ consist of the values $m_{a,F}$ for all $a\in L$. Here $m_{a,F}$ is the monic minimal polynomial over $F$ when $a$ is algebraic, and is taken to be the zero polynomial when $a$ is transcendental. If $M_F(E)=M_F(K)$ as subsets of $F[X]$, then there is an isomorphism of fields $E\cong K$ fixing $F$. Algebraicity of $K/F$ need not be an additional hypothesis: the range is taken on **all** elements of $K$, with the stated convention, whereas zero is absent from $M_F(E)$.

## Sources

- The mathlib Community, `Mathlib/FieldTheory/Isaacs.lean` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, module introduction and bibliography: the general result follows the reference I. M. Isaacs, *Roots of Polynomials in Algebraic Extensions of Fields*, *Amer. Math. Monthly* **87** (1980), 543–544 (not read; unverified).

- D. R. Hirschfeldt, K. Kramer, R. Miller and A. Shlapentokh, [*Categoricity Properties for Computable Algebraic Fields*](https://arxiv.org/pdf/1111.1211v2), *Trans. Amer. Math. Soc.* **367** (2015), no. 6, 3955–3980; locators in arXiv:1111.1211v2 (1 July 2014), Corollaries 2.7–2.8 and the proof on pp. 7–8, for detecting isomorphism using roots over the prime subfield of algebraic fields. The pinned statement compares minimal-polynomial ranges over an arbitrary base and assumes algebraicity only on the first side.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.nonempty_algEquiv_of_range_minpoly_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Isaacs.lean#L87 "Field.nonempty_algEquiv_of_range_minpoly_eq").

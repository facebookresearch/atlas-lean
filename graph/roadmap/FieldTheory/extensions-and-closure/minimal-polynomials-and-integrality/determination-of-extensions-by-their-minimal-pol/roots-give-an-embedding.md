# Roots of the minimal polynomials suffice for a field embedding

Let $E$ and $K$ be extension fields of the same field $F$, with $E/F$ algebraic. Suppose that for each $a\in E$ the minimal polynomial of $a$ over $F$ has at least one root in $K$. Then there exists a field embedding $E\longrightarrow K$ that fixes $F$. The roots in the hypothesis may be found separately: there is no requirement that a preselected root for each $a$ be its image under the embedding. Neither separability nor finite degree is assumed, and $K/F$ need not be algebraic.

## Sources

- The mathlib Community, `Mathlib/FieldTheory/Isaacs.lean` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, module introduction and bibliography: the general result follows the reference I. M. Isaacs, *Roots of Polynomials in Algebraic Extensions of Fields*, *Amer. Math. Monthly* **87** (1980), 543–544 (not read; unverified).

- D. R. Hirschfeldt, K. Kramer, R. Miller and A. Shlapentokh, [*Categoricity Properties for Computable Algebraic Fields*](https://arxiv.org/pdf/1111.1211v2), *Trans. Amer. Math. Soc.* **367** (2015), no. 6, 3955–3980; locators in arXiv:1111.1211v2 (1 July 2014), Lemma 2.6 and the proof of Corollary 2.8, pp. 7–8, for passage from finite subfields and the use of minimal-polynomial roots over the prime subfield. The pinned theorem allows arbitrary base fields and arbitrary target extensions.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.nonempty_algHom_of_exists_root](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Isaacs.lean#L41 "Field.nonempty_algHom_of_exists_root").

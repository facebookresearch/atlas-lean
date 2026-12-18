# Transferring polynomials with a root gives an embedding

Let $E$ and $K$ be extension fields of the same field $F$, with $E/F$ algebraic. For $L/F$ put $\mathcal R_F(L)=\{p\in F[X]:p(a)=0\text{ for some }a\in L\}$. If $\mathcal R_F(E)\subseteq\mathcal R_F(K)$, then there exists an embedding $E\to K$ over $F$. The hypothesis tests polynomials with coefficients in $F$, not in $E$, and asks for one root, not for splitting. No algebraicity hypothesis on $K/F$ is needed.

## Sources

- The mathlib Community, `Mathlib/FieldTheory/Isaacs.lean` at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, module introduction and bibliography: the general result follows the reference I. M. Isaacs, *Roots of Polynomials in Algebraic Extensions of Fields*, *Amer. Math. Monthly* **87** (1980), 543–544 (not read; unverified).

- D. R. Hirschfeldt, K. Kramer, R. Miller and A. Shlapentokh, [*Categoricity Properties for Computable Algebraic Fields*](https://arxiv.org/pdf/1111.1211v2), *Trans. Amer. Math. Soc.* **367** (2015), no. 6, 3955–3980; locators in arXiv:1111.1211v2 (1 July 2014), proofs of Corollaries 2.7–2.8, pp. 7–8: transfer of roots is used in one direction to obtain embeddings of the finite subfields, over the prime subfield. The pinned assertion is one-sided and does not restrict the base field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.nonempty_algHom_of_aeval_eq_zero_subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Isaacs.lean#L99 "Field.nonempty_algHom_of_aeval_eq_zero_subset").

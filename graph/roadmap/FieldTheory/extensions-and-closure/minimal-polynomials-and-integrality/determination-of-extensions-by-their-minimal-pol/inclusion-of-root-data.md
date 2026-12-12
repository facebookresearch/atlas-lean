# Transferring polynomials with a root gives an embedding

Let $E$ and $K$ be extension fields of the same field $F$, with $E/F$ algebraic. For $L/F$ put $\mathcal R_F(L)=\{p\in F[X]:p(a)=0\text{ for some }a\in L\}$. If $\mathcal R_F(E)\subseteq\mathcal R_F(K)$, then there exists an embedding $E\to K$ over $F$. The hypothesis tests polynomials with coefficients in $F$, not in $E$, and asks for one root, not for splitting. No algebraicity hypothesis on $K/F$ is needed.

## Related results

- [The minimal polynomial divides every polynomial vanishing at the element](https://github.com/facebookresearch/atlas-lean/blob/8f94662b10766b84c9a12c0654e7d66b98b6fe1e/graph/roadmap/FieldTheory/extensions-and-closure/minimal-polynomials-and-integrality/minimal-polynomial-divides-annihilators.md)

## Sources

- D. R. Hirschfeldt, K. Kramer, R. Miller and A. Shlapentokh, [*Categoricity Properties for Computable Algebraic Fields*](https://arxiv.org/pdf/1111.1211v2), arXiv:1111.1211v2 (1 July 2014), proofs of Corollaries 2.7–2.8, pp. 7–8: transfer of roots is used in one direction to obtain embeddings of the finite subfields, over the prime subfield. The pinned assertion is one-sided and does not restrict the base field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.nonempty_algHom_of_aeval_eq_zero_subset](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Isaacs.lean#L99 "Field.nonempty_algHom_of_aeval_eq_zero_subset").

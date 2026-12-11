# Two algebraic extensions with the same polynomial root data are isomorphic

Let $E/F$ and $K/F$ both be algebraic field extensions. For $L/F$ put $\mathcal R_F(L)=\{p\in F[X]:p(a)=0\text{ for some }a\in L\}$. If $\mathcal R_F(E)=\mathcal R_F(K)$, there is a field isomorphism $E\cong K$ inducing the identity on $F$. This is equality of sets of **polynomials**: the hypothesis supplies no bijection between their roots, and compares neither multiplicities nor numbers of roots.

## Sources

- D. R. Hirschfeldt, K. Kramer, R. Miller and A. Shlapentokh, [*Categoricity Properties for Computable Algebraic Fields*](https://arxiv.org/pdf/1111.1211v2), arXiv:1111.1211v2 (1 July 2014), Corollary 2.8 and proof, pp. 7–8, for the equivalence for fields algebraic over their prime subfields. The pinned implication works over any specified common base field.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Field.nonempty_algEquiv_of_aeval_eq_zero_eq](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Isaacs.lean#L106 "Field.nonempty_algEquiv_of_aeval_eq_zero_eq").

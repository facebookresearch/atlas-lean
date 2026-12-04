# Factorization of free-unitary tensor coefficients

For an infinite-dimensional complex Hilbert space H, finitely many free unitaries U_i (allowing the unit as one term), and x_i∈B(H), the norm ||sum_i U_i⊗x_i||min equals the infimum of ||sum_i a_i a_i*||^(1/2)||sum_i b_i* b_i||^(1/2) over x_i=a_i b_i with a_i,b_i∈B(H).

## Proof sketch

For T:l_infinity^n→B(H), T(alpha)=sum_i alpha_i x_i, the cb norm is the supremum over finite scalar matrix contractions. Dilate each contraction to a common finite unitary matrix and use free-group universality; finite Hilbert compressions prove the reverse bound, so ||T||cb is the stated minimal norm. Haagerup–Paulsen factorization gives T=V*pi(.)W. A minimal dilation has Hilbert dimension at most n times dim(H), hence embeds in H. The coordinate projections yield a_i,b_i with the required row/column norm cost. Conversely the operator row-column Cauchy–Schwarz estimate bounds the minimal norm by every such cost. A Nielsen free-basis change and left multiplication by a free unitary cover the term U_0=1. The zero tensor has zero factors.

## Depends on

- [Full crossed products of C*-algebras](../../../operator-k-theory/crossed-products-and-index-sequences/full-crossed-product.md)
- [Spatial C*-tensor products](../../../operator-k-theory/tensor-products-and-nuclearity/spatial-cstar-tensor-product.md)
- [Completely bounded linear maps](matrix-norms-and-complete-boundedness/completely-bounded-map.md)

## Proof depends on

- [Factorization of completely bounded maps into B(H)](duals-and-tensor-products/haagerup-paulsen-factorization.md)

## Sources

- Gilles Pisier, A simple proof of a theorem of Kirchberg and related results on C*-norms, Journal of Operator Theory35(1996),317–335; arXiv:math/9512205v1 — [source edition](https://arxiv.org/pdf/math/9512205v1), Lemmas3–4, Remark5 and their proof arguments, author pp.3–4.
- Narutaka Ozawa, About the QWEP conjecture, International Journal of Mathematics15(2004),501–530, DOI10.1142/S0129167X04002417; arXiv:math/0306067v2 — [source edition](https://arxiv.org/pdf/math/0306067v2), Lemma3.15 and its full unitary-dilation proof, author pp.12–13.

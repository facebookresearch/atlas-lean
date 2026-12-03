# An order-system dilation of Ruan matrix norms

For a complex vector space E with Ruan matrix norms, there are an abstract operator
system S and a complex linear map v:E→S such that every unital complete order embedding
j:S→B(H) makes j∘v a complete isometry.

## Proof sketch

Use the formal star space S=C⊕E⊕conjugate(E)⊕C. At a self-adjoint matrix level write an
element as [[A,X],[X*,B]], with scalar Hermitian A,B. Declare it positive when A,B≥0 and
||(A+epsilon I)^(-1/2)X(B+epsilon I)^(-1/2)||≤1 for every epsilon>0. Ruan scalar-matrix
bounds and its direct-sum maximum prove addition/compression compatibility; properness
follows from A=B=0, and the regularized test proves the Archimedean unit. Addition is
checked by factoring the sum through the scalar row[A^(1/2),C^(1/2)], block-diagonal
contractions and its column counterpart, then regularizing singular blocks. Let v(x) be
the upper off-diagonal entry. The order norm of its image under j is tested by
[[tI,j(v_n(X))],[j(v_n(X))* ,tI]]; rearranging this matrix in S makes its off-diagonal E
block a zero-padding of X, so its positivity is exactly ||X||≤t. The basic block norm
test proves the claimed complete isometry.

## Depends on

- [Ruan matrix-norm axioms](../../operator-spaces/matrix-norms-and-complete-boundedness/matrix-norm-axioms.md)
- [Abstract operator systems](abstract-operator-system.md)
- [Complete order embeddings](complete-order-embedding.md)

## Proof depends on

- [The positive two-by-two operator norm test](../../../../../operator-theory/bounded-operators/norms-and-operator-topologies/positive-two-by-two-norm-test.md)

## Sources

- Gilles Pisier, Grothendieck’s Theorem, past and present, Bulletin of the AMS 49 (2012), 237–323, DOI 10.1090/S0273-0979-2011-01348-9; arXiv:1101.4195 1101.4195v3 fixed author version — [checked edition](https://arxiv.org/pdf/1101.4195v3), Theorem 13.5, Ruan axioms and representation characterization.
- Ali S. Kavruk, Vern I. Paulsen, Ivan G. Todorov and Mark Tomforde, Tensor products of operator systems, Journal of Functional Analysis 261 (2011), 267–299, DOI 10.1016/j.jfa.2011.03.014; arXiv:0910.2210 0910.2210v3 fixed author version — [checked edition](https://arxiv.org/pdf/0910.2210v3), §3 Paulsen-system construction and matrix positivity.

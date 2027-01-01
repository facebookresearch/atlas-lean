# Higher Hessians detect strong Lefschetz elements

Let $k$ be a field of characteristic zero and let $F\in k[x_1,\ldots,x_n]$ be a nonzero homogeneous polynomial of degree $D\ge 1$. The polynomial ring $Q=k[X_1,\ldots,X_n]$ acts by constant-coefficient differentiation: $X_i$ acts as $\partial/\partial x_i$. Give

$$
A=Q/\operatorname{Ann}_Q(F),\qquad \operatorname{Ann}_Q(F)=\{P\in Q:P(\partial)F=0\},
$$

its standard grading, and write $A_d$ for its degree-$d$ component.

For each $1\le d\le\lfloor D/2\rfloor$, choose homogeneous operators $\alpha_1,\ldots,\alpha_{h_d}\in Q_d$ whose classes form a $k$-basis of $A_d$, where $h_d=\dim_k A_d$. The higher Hessian for this basis is the polynomial

$$
H_d(F)=\det\!\left((\alpha_i\alpha_j)(\partial)F\right)_{1\le i,j\le h_d}.
$$

For $a=(a_1,\ldots,a_n)\in k^n$, let $L$ be the class of $\sum_i a_iX_i$ in $A_1$. In the graded algebra $A$, $L$ is a **strong Lefschetz element** when multiplication by $L^{D-2d}$ gives a bijection $A_d\to A_{D-d}$ for every $0\le d\le\lfloor D/2\rfloor$. These maps are all bijective **if and only if**

$$
F(a)\ne0\quad\text{and}\quad H_d(F)(a)\ne0\quad\text{for every }1\le d\le\lfloor D/2\rfloor.
$$

The degree-zero test is $F(a)\ne0$. All the positive-order determinants are evaluated at the same coefficient vector $a$; their nonvanishing there does not depend on the chosen bases.

## Depends on

- [Iterated partial derivatives of a homogeneous polynomial](../../multivariate-polynomials-and-their-coefficients/partial-derivatives-of-homogeneous-polynomials/iterate-pderiv.md) gives the degree reduction under differentiation; each entry of the order-$d$ matrix is homogeneous of degree $D-2d$.
- [Field](../../../rings-and-fields/field.md), for the coefficient field $k$.
- [Characteristic of a field](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/characteristic-and-prime-subfield.md), for the hypothesis that $k$ has characteristic zero.
- [Quotient ring of a commutative ring by an ideal](../../../../RingTheory/commutative-rings/ideals-and-ideal-operations/quotient-ring.md) gives the quotient in which $L$ and the operator classes are taken; changing a representative by an operator annihilating $F$ leaves the matrix unchanged.
- [Quotient Grading](../../../../RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/quotient-grading.md), for the grading of $A$ by the homogeneous ideal $\operatorname{Ann}_Q(F)$ and its components $A_d$.
- [Leibniz formula for the determinant](../../../../LinearAlgebra/determinants-and-matrix-identities/determinants-of-matrices/leibniz-formula/det-apply.md), for the determinant defining $H_d(F)$.

## Proof depends on

- Proposition 2.1 (v3, p. 4) supplies the perfect product pairing in complementary degrees, so bijectivity of multiplication by $L^{D-2d}$ is equivalent to nondegeneracy of the pairing $(u,v)\mapsto L^{D-2d}uv$ on $A_d$ with values in $A_D\cong k$.
- For a homogeneous form $G$ of degree $m$, the identity $L^mG=m!\,G(a)$ for the differential representative of $L$ (v3, p. 7) identifies that pairing matrix with the evaluated derivative matrix times the nonzero scalar $(D-2d)!$.

## Expansion

Formalize the test for a specified linear element of this quotient, including the condition from multiplication between the bottom and top graded components.

## Sources

- Toshiaki Maeno and Junzo Watanabe, *Lefschetz elements of Artinian Gorenstein algebras and Hessians of homogeneous polynomials*, *Illinois J. Math.* **53** (2009), no. 2, 591–603, Zbl 1200.13031. Locators refer to [arXiv:0903.3581v3](https://arxiv.org/pdf/0903.3581v3): differential-operator presentation, p. 2; Definitions 1.1–1.2, p. 3; Proposition 2.1, p. 4; Definition 3.1, p. 6; Theorem 3.1 and proof, p. 7. Theorem 3.1 reproduces Watanabe’s earlier criterion, cited there as [17, Theorem 4].

# Counting irreducible cubics with prescribed trace and norm

Let $q=p^r$ with $p$ prime and $r\ge 1$, and take $a,b\in\mathbb F_q^\times$. Put $c=b/a^3$. Write $N_3(a,b)$ for the number of elements $\alpha\in\mathbb F_{q^3}$ with trace $a$ and norm $b$ relative to $\mathbb F_q$:

$$
\alpha+\alpha^q+\alpha^{q^2}=a,\qquad \alpha\,\alpha^q\alpha^{q^2}=b.
$$

Write $P_3(a,b)$ for the number of monic irreducible polynomials in $\mathbb F_q[T]$ of the form $T^3-aT^2+uT-b$, with $u\in\mathbb F_q$ unrestricted. The element count includes elements of the base field satisfying the two conditions; the polynomial count requires degree three and irreducibility.

Let $C_c\subseteq\mathbb P^2_{\mathbb F_q}$ be the projective plane cubic

$$
Y^2Z+cYZ^2+XYZ=X^3.
$$

Then

$$
N_3(a,b)=\#C_c(\mathbb F_q),\qquad
3P_3(a,b)=\#C_c(\mathbb F_q)-\varepsilon,\qquad
\varepsilon=\begin{cases}1,&p\ne3\ \text{and}\ 27c=1,\\0,&\text{otherwise}.\end{cases}
$$

Here $27c=1$ is an equality in $\mathbb F_q$. The count is of rational points on the displayed projective curve itself, including in the singular case. The subtraction removes a base-field element from $N_3(a,b)$, not a point at infinity from the definition of the curve count.

In the exceptional case $p\ne3$ and $b=(a/3)^3$, the polynomial count is

$$
P_3(a,b)=\begin{cases}
(q+1)/3,& p\equiv2\pmod 3\ \text{and}\ r\ \text{is odd},\\
(q-1)/3,&\text{otherwise}.
\end{cases}
$$

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the two finite fields; in the cubic extension the three conjugates used for trace and norm are indexed by the identity and the first two powers of the $q$-power Frobenius.
- [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) gives the coefficient representation used to prescribe the terms in $T^2$ and $T^0$ separately.
- [Monic irreducible polynomials](../../../../../NumberTheory/function-fields/prime-factors-of-given-multiplicity-in-h-free-po/monic-irreducible.md) defines the class of cubics that $P_3(a,b)$ counts.
- [Projective space](../../../../../AlgebraicGeometry/varieties-and-projective-geometry/degrees-intersections-and-resultants/b-zout-s-theorem/proj-space.md) gives the projective plane $\mathbb P^2_{\mathbb F_q}$ whose rational points on $C_c$ are counted.
- [Is Homogeneous polynomial](../../../../../AlgebraicGeometry/elliptic-curves/weierstrass-equations-and-coordinates/elliptic-curves-in-projective-coordinates/is-homogeneous-polynomial.md) gives degree-three homogeneity of the projective Weierstrass equation; here $C_c(\mathbb F_q)$ consists of its nonzero solution triples over $\mathbb F_q$ modulo simultaneous nonzero scalar multiplication.

## Proof depends on

- Theorem 4.1 (v5, p. 8), specialized to $m=t=3$, relates the trace-and-norm count to the number of ordered triples over the base field with sum one and product $c$.
- Equations (5.1)–(5.2) (v5, p. 11) express $N_3(a,b)$ as three plus the number of affine solutions of $x^2y+xy^2-xy=-c$.
- The base-field change of projective model (v5, p. 12) identifies the completion of this affine cubic, including its three points at infinity, with $C_c$.
- Lemma 2.1 (v5, pp. 3, 12) removes the base-field contribution to obtain $3P_3(a,b)$ from $N_3(a,b)$: a base-field element $v$ contributes precisely if $3v=a$ and $v^3=b$.

## Expansion

Formalize Moisio's two counts using the rational points of the projective cubic, and the separate evaluation of the irreducible count under the exceptional condition.

## Sources

- Marko Moisio, [*Kloosterman sums, elliptic curves, and irreducible polynomials with prescribed trace and norm*](https://doi.org/10.4064/aa132-4-3), *Acta Arithmetica* **132** (2008), no. 4, 329–350. Locators for [arXiv:0706.2112v5](https://arxiv.org/pdf/0706.2112v5): definitions on pp. 1–3; Theorem 5.1 and its proof on pp. 11–12; Corollary 5.2 on p. 12.

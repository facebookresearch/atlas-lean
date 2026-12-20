# Degree of an irreducible polynomial fixed by a noncyclic projective group

Let $q$ be a prime power and let $f\in\mathbb F_q[x]$ be monic and irreducible, of degree $n\ge2$. For an invertible matrix $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ over $\mathbb F_q$, write $[A]$ for its class modulo nonzero scalar matrices in $\mathrm{PGL}_2(\mathbb F_q)$. Put

$$
T_A(f)(x)=(bx+d)^n f\!\left(\frac{ax+c}{bx+d}\right),\qquad
[A]*f=\frac{T_A(f)}{\operatorname{lc}(T_A(f))},
$$

where the prefactor clears the denominator and $\operatorname{lc}$ is the leading coefficient. Thus $[A]*f=f$ means that $T_A(f)$ is a nonzero scalar multiple of $f$ before normalization.

Let $G\le\mathrm{PGL}_2(\mathbb F_q)$ be noncyclic. If $[A]*f=f$ for every $[A]\in G$, then $n=2$. This restricts the degree of a common invariant; it does not assert that $G$ has one.

## Depends on

- [The Galois field with pⁿ elements](../../../finite-field-existence.md) supplies the field of prime-power size over which the polynomial and matrix are defined.
- In the ring of [Polynomials in one variable over a semiring](../../../../../Algebra/polynomials/univariate-polynomial-arithmetic/polynomial-ring.md) with coefficients in $\mathbb F_q$, monicity means leading coefficient one, and [Irreducible elements in a monoid](../../../../../Algebra/divisibility-and-gcd/irreducible-elements.md) gives the factorization condition on $f$.
- [Center of the general linear group and its action on lines](../../../../../GroupTheory/linear-groups/general-linear-groups/centers-and-orders/general-linear-center.md) identifies the nonzero scalar matrices used in passing from $A$ to its projective class.
- [Projectivity and projective linear group](../../../../../Geometry/affine-and-projective-geometry/projective-transformations-and-cross-ratio/projectivity-and-projective-linear-group.md) supplies $\mathrm{PGL}_2(\mathbb F_q)=\mathrm{GL}_2(\mathbb F_q)/\mathbb F_q^\times I$, the group containing $G$.
- [Cyclic group](../../../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) specifies the excluded case of a group with a single generator; the fixed-polynomial condition says that $G$ lies in the [Stabilizer of a point under a group action](../../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md), with $f$ as the point.

## Proof depends on

- Lemma 2.1 (v1, p. 3), recalled from Stichtenoth and Topuzoğlu, gives the [Action of a monoid or a group on a set](../../../../../GroupTheory/permutation-groups/group-actions/group-action.md) here: the normalized transformation preserves monicity, irreducibility and degree, respects the product of projective matrices, and sends the identity to the identity permutation.
- For a root $\alpha$ of $f$, Lemma 3.2 (v1, pp. 5–6) detects $[A]$-invariance by whether $(d\alpha-c)/(a-b\alpha)$ is a Frobenius conjugate $\alpha^{q^r}$, and gives the composition law for these transformations of roots.
- Lemma 3.3 (v1, p. 6) shows that distinct projective transformations cannot take the same value at a root of degree greater than two, since equality there would give a nonzero equation of degree at most two over $\mathbb F_q$.
- Section 3.1 (v1, p. 6) reduces to two generators and uses Lemmas 2.3–2.4 to replace them by powers generating the same cyclic subgroups; comparing their Frobenius actions at a root of degree greater than two forces the generators to commute and their appropriate powers to coincide.
- Proposition 3.4 (v1, pp. 6–7) makes the last step explicit: commuting generators $g_1,g_2$ of orders $d_1,d_2$ with $g_1^{d_1/e}=g_2^{d_2/e}$, where $e=\gcd(d_1,d_2)$, generate a cyclic subgroup of $\mathrm{PGL}_2(\mathbb F_q)$.

## Expansion

Formalize the monic action and the degree restriction for a polynomial fixed by every member of a noncyclic subgroup.

## Sources

- Lucas Reis, [*On the existence and number of invariant polynomials*](https://doi.org/10.1016/j.ffa.2019.101605), *Finite Fields and Their Applications* **61** (2020), article 101605. Locators for [arXiv:1811.02537v1](https://arxiv.org/abs/1811.02537v1): Definitions 1.1–1.2, pp. 1–2; Theorem 1.3, p. 2; Lemmas 2.1 and 2.3–2.4, p. 3; action on roots and proof, §3, pp. 5–7. As Reis recalls on p. 2, Stichtenoth and Topuzoğlu treated the full projective group and Reis's earlier work treated the noncyclic $p$-group case, where $p$ is the characteristic.

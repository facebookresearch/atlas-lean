# A discriminant test for quaternion division in an odd tower

Let $F$ be a quadratic number field, let $\Delta_F$ denote its field discriminant, and let $h_F$ be its ideal class number. Fix an odd prime $\ell$. Consider a number field $K$ containing $F$ in either of these two settings:

1. $K/\mathbb Q$ is Galois with dihedral group of order $2\ell$, and $[K:F]=\ell$.
2. $\ell\mid h_F$ and $K/F$ is an unramified abelian extension of degree $\ell^n$ for some integer $n\ge 1$.

Let $p$ and $q$ be distinct positive odd primes. Assume that at least one of them is $1$ modulo $4$, and that $\left(\frac{p}{q}\right)=-1$. Write $H_K(p,q)$ for the quaternion algebra over $K$ with basis $1,i,j,ij$ and defining relations $i^2=p$, $j^2=q$ and $ij=-ji$.

**Theorem.** Every nonzero element of $H_K(p,q)$ is invertible if and only if

$$
\left(\frac{\Delta_F}{p}\right)=1
\quad\text{or}\quad
\left(\frac{\Delta_F}{q}\right)=1.
$$

The symbols are Legendre symbols. Either equality suffices; a prime dividing $\Delta_F$ gives symbol zero, not one. The discriminant in the test is that of $F$, though the algebra in the conclusion has scalars in $K$.

## Depends on

- [The discriminant of a quadratic field](../../../../NumberTheory/algebraic-number-theory/quadratic-fields/ideals-and-orders-in-quadratic-fields/quadratic-orders-over-the-integers/discr-eq-of-sq-eq.md) specifies the integer $\Delta_F$ used in both [Legendre symbol](../../../../NumberTheory/congruences/power-residues-reciprocity/legendre-symbol-and-euler-s-criterion/legendre-symbol.md) tests.
- [Four equivalent characterizations of finite Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md) supplies the field-extension convention, and [Dihedral group](../../../../GroupTheory/group-basics/standard-families-of-groups/dihedral-groups/dihedral-group.md) fixes the order convention in the first case.
- [The class group of a number field is finite](../../../../NumberTheory/algebraic-number-theory/number-fields-embeddings/class-group-finite.md) gives finiteness of $\mathrm{Cl}(\mathcal O_F)$, whose cardinality is $h_F$ (`NumberField.classNumber`); [Everywhere unramified extension](../../../../NumberTheory/algebraic-number-theory/discriminants-ramification/class-field-towers/is-everywhere-unramified.md) describes the unramified condition on $K/F$.
- As in [Splitting of $H_{a,b}$ by the Hilbert symbol](../nonempty-alg-equiv-matrix-iff-hilbert-sy.md), splitting over a field $E$ means that the quaternion algebra is isomorphic as an $E$-algebra to $M_2(E)$.

## Proof depends on

- Proposition 2.4 (v1, p. 2) gives the dichotomy for quaternion algebras in characteristic different from two: a nonsplit quaternion algebra is a division algebra.
- Proposition 2.6 (v1, p. 3) recalls the authors’ quadratic-field criterion: under the stated prime hypotheses, $H_F(p,q)$ is a division algebra exactly when at least one of the two displayed symbols is one.
- Remark 3.1 (v1, p. 4), recalled from an exercise of T. Y. Lam, says that a quaternion algebra over $F$ splits over a finite odd-degree extension exactly when it already splits over $F$, and $[K:F]$ is odd in either tower.

## Expansion

Formalize the discriminant test over $K$ with the two tower hypotheses and the stated restrictions on $p$ and $q$.

## Sources

- Vincenzo Acciaro, Diana Savin, Mohammed Taous and Abdelkader Zekhnini, [*On quaternion algebras over some extensions of quadratic number fields*](https://doi.org/10.1007/s40590-021-00365-9), *Bol. Soc. Mat. Mex.* (3) **27** (2021), no. 3, Paper 59. Locators refer to [arXiv:2004.01040v1](https://arxiv.org/pdf/2004.01040v1): §1, p. 1 (quaternion algebra and splitting); Proposition 2.4, p. 2; Proposition 2.6, p. 3; Remark 3.1 and the tower conventions, p. 4; Proposition 3.6 and its proof, pp. 4–5.

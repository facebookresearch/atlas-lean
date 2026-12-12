# Indecomposability of conservative complex polynomials

Let $C\in\mathbb C[z]$. Call $C$ **conservative** if $C(\zeta)=\zeta$ for every $\zeta\in\mathbb C$ satisfying $C'(\zeta)=0$. Two polynomials are **affinely conjugate** if one has the form $A^{-1}\circ C\circ A$ for the other polynomial $C$, with $A(z)=az+b$ and $a\ne 0$. The affine map on the left of $C$ must be the inverse of the one on its right.

Suppose $C$ is conservative and is not affinely conjugate to $z\mapsto z^n$ for any composite positive integer $n$. Then $C$ is **indecomposable**: there are no $G,H\in\mathbb C[z]$ such that

$$
C=G\circ H,\qquad \deg G>1,\qquad \deg H>1.
$$

## Depends on

- [Polynomials in one variable over a semiring](../polynomial-ring.md), here over $\mathbb C$, and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), here substitution in one variable.
- [Finitely many critical values](finite-set-of-critical-value.md) describes critical values as images of derivative zeros; Pakovich, §2 (v3, p. 2), specifies the fixed-point condition and conjugacy by a degree-one polynomial.

## Proof depends on

- Pakovich, proof of Proposition 2.2 (v3, p. 6), uses the [Chain rule for derivatives of functions of one variable over normed fields](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) and factorization over $\mathbb C$ ([Nonconstant complex polynomials have a root](../../../zeros-of-polynomials/real-rooted-polynomials/roots-ne-zero-of-nat-degree-pos.md)) to analyze the fibers of a putative inner factor above critical points of the outer factor.

## Expansion

Formalize the indecomposability criterion of Pakovich's Proposition 2.2, using affine conjugacy for its composite-power exception.

## Sources

- F. Pakovich, [*Conservative polynomials and yet another action of $\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ on plane trees*](https://doi.org/10.5802/jtnb.622), *Journal de Théorie des Nombres de Bordeaux* **20** (2008), no. 1, 205–218. Locators for [arXiv:math/0404478v3](https://arxiv.org/pdf/math/0404478v3): §2, p. 2 (conservative polynomials and affine equivalence); Proposition 2.2 and proof, p. 6 (indecomposability).

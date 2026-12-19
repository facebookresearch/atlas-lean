# A proper subgroup between the affine and tame groups in three variables

Let $K$ be any field. Consider triples of polynomials in $K[x,y,z]$ that admit an inverse under polynomial substitution. The product $fg$ is $f\circ g$: substitute the coordinates of $g$ into those of $f$. These are formal maps, not just functions on $K^3$.

Write $A=\mathrm{Aff}_3(K)$ for the invertible affine maps and $B=\mathrm{BA}_3(K)$ for the triangular subgroup. An element of $B$ has the form

$$
(a x+P(y,z),\ b y+Q(z),\ c z+d),\qquad a,b,c\in K^\times,\quad d\in K.
$$

Here $P\in K[y,z]$ and $Q\in K[z]$. The tame group is $T=\langle A,B\rangle$. Define

$$
\pi=(y,x,z),\qquad \beta=(x+y^2(y+z^2)^2,\ y+z^2,\ z),\qquad
\theta_N=(\pi\beta)^N\pi(\pi\beta)^{-N}.
$$

For every integer $N\ge3$, adjoining the involution $\theta_N$ to $A$ gives a subgroup $H_N$ satisfying **both strict inclusions**

$$
A\ \subsetneq\ H_N=\langle A,\theta_N\rangle\ \subsetneq\ T.
$$

In the terminology of Edo–Lewis, $\theta_N$ is tame but not co-tame: together with $A$ it does not generate all of $T$. In particular $A$ is not a maximal subgroup of $T$.

## Depends on

- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md) and [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for the polynomial coordinates and their multiplication by substitution.
- Edo–Lewis, Definition 1 (p. 2), §2.2 (p. 4) and §3 (p. 5), for co-tameness, the affine and triangular groups, and the conjugate of the swap.

## Proof depends on

- Theorem 3 (pp. 7–8) gives the substitutions that preserve the support class $\mathcal P^*$ defined in §3.1 (p. 5).
- Corollary 4 (p. 8) puts the image of $y$ for a word alternating between $\theta_N$ and affine factors, with interior affine factors outside the diagonal subgroup $A_4$ of §3.2 (p. 7), in $\mathcal P^*$ after affine changes at both ends.
- Corollary 5 (p. 8) gives this support constraint for every nonaffine element of $H_N$.
- Corollary 7 (p. 9) excludes from $H_N$ a nonaffine tame map taking every degree-one polynomial to one of total degree at most five.

## Expansion

State the two strict inclusions with the indicated conjugate of $\pi$ as the additional generator, and deduce the nonmaximality of $A$.

## Sources

- Eric Edo and Drew Lewis, [*The affine automorphism group of $\mathbb A^3$ is not a maximal subgroup of the tame automorphism group*](https://doi.org/10.1307/mmj/1441116658), *Michigan Math. J.* **64** (2015), no. 3, 555–568. Locators refer to [arXiv:1410.0901v1](https://arxiv.org/pdf/1410.0901v1): Main Theorem (first assertion) and Definition 1, p. 2; Corollary 1, p. 3; §§2.2–3.2, pp. 4–7; Theorem 3 and Corollaries 4, 5 and 7, pp. 7–9.

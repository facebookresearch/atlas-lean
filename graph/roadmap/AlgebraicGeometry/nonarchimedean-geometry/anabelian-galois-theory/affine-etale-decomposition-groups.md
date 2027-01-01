# Decomposition groups in the full fundamental group of an affine curve

Let $U$ be a smooth geometrically connected affine hyperbolic curve over a finite field $k$,
with smooth compactification $C$. Put $\Pi_U=\pi_1^{\mathrm{\acute et}}(U)$, using the full
arithmetic group. For a closed point $x$ of $C$, choose a prolongation of its place to the
extension of $k(C)$ given by the universal étale cover of $U$. Write $[D_x]$ for the conjugacy
class in $\Pi_U$ of the stabilizer of this prolongation. For $x\in U$ this is the class of
the image of the absolute Galois group of the residue field under the map induced by $x$.

Let $V$ be another such curve, with compactification $C'$, over a finite field. An isomorphism
of profinite groups $\Pi_U\xrightarrow{\sim}\Pi_V$ carries the following two sets onto their
respective counterparts for $V$:

$$
\{[D_x]: x\text{ a closed point of }U\},\qquad
\{[D_x]: x\in C\setminus U\}.
$$

## Depends on

- [Hyperbolic curves and their boundaries](hyperbolic-curves-and-isomorphism-conjecture.md)
- [The homotopy exact sequence](homotopy-exact-sequence-for-etale-fundamental-group.md)
- [Finite étale covers](../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md)

## Proof depends on

- [Detecting point sections by finite étale covers](finite-field-point-sections.md)

## Expansion

Recover the arithmetic quotient and its Frobenius. Use the trace formula to test for points on
covers, allowing finite constant extensions for non-rational points and tracking the residue
field. At a missing point one must recognize the family of possible sections into its
decomposition group and generate the group from their images, rather than take a single image.

## Sources

- Hiroaki Nakamura, Akio Tamagawa and Shinichi Mochizuki,
  [*The Grothendieck Conjecture on the Fundamental Groups of Algebraic Curves*](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Grothendieck%20Conjecture%20on%20the%20Fundamental%20Groups%20of%20Algebraic%20Curves.pdf),
  Sugaku 50 (1998), authors’ English text, §1.1, p. 2, and §3.1, step (i), pp. 9–10.

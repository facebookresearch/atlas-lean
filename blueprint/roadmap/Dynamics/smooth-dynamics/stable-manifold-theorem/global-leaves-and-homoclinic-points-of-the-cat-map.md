# Global leaves and homoclinic points of the cat map

Two short segments through the origin on a torus can meet only there, even though extending those same segments along their lines produces infinitely many crossings. For Arnold’s cat map there is a way to name every crossing: lift it along each line and subtract the lifts. The difference is an integer vector.

Write $[v]$ for the class of a column vector in $\mathbb T^2=\mathbb R^2/\mathbb Z^2$. The map $T[x,y]=[2x+y,x+y]$ is invertible because its integer matrix $A$ has determinant one. Its eigenvalues are $s=(3-\sqrt5)/2$ and $u=(3+\sqrt5)/2$, with $0<s<1<u$. For $j=s,u$ the line $E_j$ of slope $j-2$ is the corresponding eigenspace. Both slopes are irrational.

## Expansion

1. The points tending to zero under forward iteration are exactly the image of $E_s$; those tending to zero under backward iteration are exactly the image of $E_u$. Both are dense, injectively immersed real lines, not embedded circles or embedded lines.
2. If $P_s,P_u$ denote the projections for this splitting, the common points form a group $H$. The map $h(k)=[P_s k]=[-P_u k]$ is an additive bijection from $\mathbb Z^2$ to $H$, with $T h(k)=h(Ak)$. The label zero denotes the fixed point; the other labels give its nontrivial homoclinic points.
3. The group $H$ is countable and dense, but each nonzero member has distinct iterates whose closure is just its full orbit together with zero. The two immersed branches cross transversely at each of these points, without creating a second intersection of the short plaques based at zero.

## Depends on

- [The product torus](../../ergodic-theory/lax-approximation-theorem/torus.md)
- [Hyperbolicity of a linear map](is-hyperbolic-linear.md)

## Proof depends on

- [The coset equality criterion](../../../GroupTheory/group-basics/left-coset-equality-criterion.md) identifies equality of the two projected lifts with an integer displacement (in additive notation).
- [Weyl’s criterion](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/weyl-criterion.md) gives density of the multiples of an irrational slope modulo one: for each nonzero integer frequency the exponential sum is a geometric sum with ratio different from one, bounded independently of its length.

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, E.80, p. 318; correction and figures, p. 332 (same PDF page numbers). The exercise asks about the two leaves and the full orbit of a crossing.
- A. Manning and K. Schmidt, [*Common Homoclinic Points of Commuting Toral Automorphisms*](https://www.esi.ac.at/preprints/esi503.pdf), ESI 503 (1997), §1, printed p. 1 (PDF p. 2), before (1.1): the intersection with lattice translates for a single automorphism.
- N. Sidorov and A. Vershik, [*Bijective Arithmetic Codings of Hyperbolic Automorphisms of the 2-Torus, and Binary Quadratic Forms*](https://arxiv.org/pdf/math/9810085v1), §1.1, Lemma 1.1 and Remark 1, pp. 5–6 (PDF pp. 5–6). Projecting an integer vector onto the unstable rather than the stable line gives the label with the opposite sign here.
- B. Solomyak, [*Dynamical Systems*, Lecture 11](https://u.math.biu.ac.il/~solomyb/TEACH/19/DYN/lec11.pdf), 3 January 2019, p. 1 (PDF p. 1), Example 1.4 and Lemmas 1.7–1.9, on irrational eigenslopes, winding and density.

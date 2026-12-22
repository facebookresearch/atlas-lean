# Global leaves and homoclinic points of the cat map

Start at zero on the torus and draw two short segments, one in each eigendirection of Arnold’s cat map. They meet only at zero. Extend both along their lines, however, and their crossings are dense. There is a way to name every crossing: lift it along each line and subtract the lifts. The difference is an integer vector.

Write $[v]$ for the class of a column vector in $\mathbb T^2=\mathbb R^2/\mathbb Z^2$. The map $T[x,y]=[2x+y,x+y]$ is invertible because its integer matrix $A$ has determinant one. Its eigenvalues are $s=(3-\sqrt5)/2$ and $u=(3+\sqrt5)/2$, with $0<s<1<u$. For $j=s,u$ the line $E_j$ of slope $j-2$ is the corresponding eigenspace. Both slopes are irrational.

## Finding the right lift

Forward convergence asks that *every* sufficiently late iterate lie near zero, not just that some subsequence return there. A vector on $E_s$ gives such a point immediately. Conversely, suppose $T^n x\to 0$. In the Euclidean quotient metric choose a radius $r<1/2$ so small that $(1+\|A\|)r<1$ and $(1+\|A^{-1}\|)r<1$. For all $n$ beyond one time $N$, the class $T^n x$ has a unique representative $v_n$ in the open ball of radius $r$ about zero. Its norm is the distance of that class from zero, so $v_n\to0$. The difference $Av_n-v_{n+1}$ is an integer vector shorter than one. It vanishes: from time $N$ on, these representatives really are successive iterates in the plane. Thus $v_N$ has no expanding component. Pulling it back by $A^{-N}$ gives a stable lift of $x$. This proves existence of the right lift, not convergence of every lift. For example, a nonzero lattice vector also represents zero but need not approach zero in the plane. Applying the same argument to the integer matrix $A^{-1}$ identifies the backward-convergent points with the image of $E_u$.

Here one can use the usual geometry of an irrational winding. For slope $b$, the map $t\mapsto[(t,bt)]$ is an immersion because the quotient is locally a translation chart. It is injective for irrational $b$: both $t-t'$ and $b(t-t')$ can be integers only if $t=t'$. Over first coordinate $[a]$ its second coordinates are $[ba+nb]$ for integers $n$. These are dense in the circle but do not exhaust it, so the line is dense and not closed. There are positive integers tending to infinity with $[nb]\to0$. The corresponding points on the line tend to its origin in the torus, not in its real parameter. This is why an immersed line here is not an embedded one.

## What an integer vector records

A crossing has a stable lift $v$ and an unstable lift $w$. Their equality on the torus says exactly that $k=v-w$ belongs to $\mathbb Z^2$. Conversely, split any integer vector as $k=P_s k+P_u k$ with components on the two eigenlines. Then $P_s k$ and $-P_u k$ differ by $k$; they give the same torus point. This construction recovers the original lifts, because a vector has only one decomposition into these two directions. If its stable lift is integral, it must vanish: the stable slope is irrational. The remaining vector $k$ then lies on the unstable line and is integral, so it too vanishes. Thus the homomorphism $h:k\mapsto[P_s k]$ has trivial kernel and misses no crossing. Since $A$ preserves both summands, it commutes with the projections and $T h(k)=h(Ak)$. In particular the lattice origin labels the fixed point, not a nontrivial homoclinic. This labels the intersection as an *abstract* group, not as a discrete subset of the torus. Nor is it the kernel of $A-I$ on the torus: that kernel describes fixed points.

For a concrete crossing take $k=(1,0)$. Put $b=s-2$ and $e=(1,b)$. Symmetry of $A$ makes the eigendirections perpendicular, so the stable lift of this point is $v=e/(1+b^2)$; the unstable lift is $v-(1,0)$. Moving forward, use $v$ to see contraction. Moving backward, use the other lift. Using the same lift for both tails would hide one of them.

## The whole group and one orbit

For $k=(m,n)$ the orthogonal projection is $P_s k=(m+bn)e/(1+b^2)$. The numerators form a dense subgroup of the real line: the fractional parts of $bn$ approximate any fractional part, and $m$ adjusts the integer part. The projected lattice is therefore dense *in the stable line before taking the quotient*. Its image in the torus has closure containing the entire winding of that line, hence the whole torus. Countability comes from the integer labels. Density of the two leaves alone would not prove this: a proper dense subgroup and any distinct coset of it are dense and disjoint.

Now fix $k\ne0$. For $n\ge0$, representatives at times $n$ and $-n$ are respectively $s^nP_s k$ and $-u^{-n}P_u k$. Their norms tend to zero. If two iterates agreed, invertibility would give a positive period, and a constant subsequence of the forward orbit would force $h(k)=0$. So all iterates are distinct and none is zero. Outside any neighbourhood of zero only finitely many can occur, since both tails lie inside it. The only accumulation point is zero; for $k=0$ the orbit is just the fixed point.

This also explains the contrast with the [local intersection theorem](stable-unstable-manifolds-exist.md), which confines the forward orbit and a backward prehistory to a neighbourhood. At any global crossing the two branches have distinct tangent lines in a translation chart and cross transversely. At zero the short plaques lifted to the ball of radius $r$ meet only at zero: two lifts there differing by a lattice vector must coincide, and the eigenlines meet only at the origin. A nonzero homoclinic orbit cannot stay in that ball’s image for all integer times. Otherwise its unique small representatives would form a bounded two-sided linear orbit, with neither an expanding nor a contracting component. Transversality concerns those branches, not the entire dense images in a chart.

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
- [Stable projection formula for toral homoclinic points](stable-projection-formula-for-toral-homoclinic-points.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, E.80, p. 318; correction and figures, p. 332 (same PDF page numbers). The exercise asks about both leaves and the full orbit of a crossing; the figures illustrate the winding lines. Earlier version: [2022–23 notes](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_SysDynM2.pdf), E.26, pp. 153–154, correction pp. 164–165 (same PDF pages). The 2024–25 TD4 sheets ([French](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4SysDyn2024.pdf), [English](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4SysDyn2024_en.pdf)), Ex. 2, p. 2 in each PDF, stop at identifying the leaves and proving their density.
- A. Manning and K. Schmidt, [*Common Homoclinic Points of Commuting Toral Automorphisms*](https://doi.org/10.1007/bf02785584), *Israel Journal of Mathematics* **114** (1999), 289–299. In the [open preprint, ESI 503 (1997)](https://www.esi.ac.at/preprints/esi503.pdf), see §1, printed p. 1 (PDF p. 2), before (1.1): the intersection with lattice translates for a single automorphism.
- N. Sidorov and A. Vershik, [*Bijective Arithmetic Codings of Hyperbolic Automorphisms of the 2-Torus, and Binary Quadratic Forms*](https://arxiv.org/pdf/math/9810085v1), §1.1, Lemma 1.1 and Remark 1, pp. 5–6 (PDF pp. 5–6). Projecting an integer vector onto the unstable rather than the stable line gives the label with the opposite sign here.
- B. Solomyak, [*Dynamical Systems*, Lecture 11](https://u.math.biu.ac.il/~solomyb/TEACH/19/DYN/lec11.pdf), 3 January 2019, p. 1 (PDF p. 1), Example 1.4 and Lemmas 1.7–1.9, on irrational eigenslopes, winding and density.
- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups*, vol. I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §19.3, p. 565 (PDF p. 565): the topology of an immersed irrational winding versus its subspace topology.

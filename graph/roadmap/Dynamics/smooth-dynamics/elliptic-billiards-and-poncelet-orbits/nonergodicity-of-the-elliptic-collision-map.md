# Nonergodicity of the elliptic billiard collision map

Let $a>b>0$ and take the planar billiard inside the ellipse

$$
\frac{x^2}{a^2}+\frac{y^2}{b^2}=1.
$$

Let $L$ be its perimeter and $T$ the collision map on $\Sigma=(\mathbb R/L\mathbb Z)\times(0,\pi)$, with arclength $s$ and inward angle $\theta$ from the oriented tangent. The map sends a boundary point and its outgoing unit velocity to the next boundary point and the velocity after reflection there.

With the invariant collision probability $d\mu=(2L)^{-1}\sin\theta\,ds\,d\theta$, the map $T$ is **not ergodic**. There is a Borel set $A\subseteq\Sigma$ such that

$$
T^{-1}(A)=A,\qquad 0<\mu(A)<1.
$$

No periodicity of the trajectories is assumed.

## Depends on

- [Point of an ellipse with a given eccentric anomaly](ellipse-point.md), for the table boundary.
- [Boundary return map of a convex planar billiard](boundary-return-map-of-a-convex-billiard.md), for the outgoing states and $T$.
- [Invariant collision probability of a convex planar billiard](invariant-collision-probability-of-a-convex-billiard.md), for the invariant probability and its angle convention.
- [Invariant sets modulo null sets](../../ergodic-theory/ergodic-transformations/invariant-sets-modulo-null-sets.md), for ergodicity with respect to $\mu$.

## Proof depends on

- [Ergodic iff invariants Trivial](../../ergodic-theory/ergodic-structure/ergodic-iff-invariants-trivial.md), for the test by exactly invariant Borel sets.

## Related results

- [Points on a confocal caustic of an ellipse](on-caustic.md), for the confocal ellipse associated to near-tangent flights when $a>b$. This interpretation does not require every flight to have an elliptic caustic.

## Sources

- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf#page=35), PDF of 20 February 2010, §2.5, Proposition 2.8, pp. 13–14, for the measure; §4.1, p. 27, for the invariant-set criterion; Exercise E.4.24, p. 35, and its answer on p. 36, for nonergodicity via confocal caustics.
- M. Bialy and S. Tabachnikov, [*Dan Reznik's identities and more*](https://arxiv.org/abs/2001.08469v2), arXiv:2001.08469v2, §3, Lemma 3.1 and the paragraph after its proof, pp. 3–4 (not read; unverified). This is the earlier reference for the ellipse support function and the Joachimsthal integral.
- M. Bialy and S. Tabachnikov, *Dan Reznik's identities and more*, *European Journal of Mathematics* 8 (2022), no. 4, 1341–1354 (not read; unverified).

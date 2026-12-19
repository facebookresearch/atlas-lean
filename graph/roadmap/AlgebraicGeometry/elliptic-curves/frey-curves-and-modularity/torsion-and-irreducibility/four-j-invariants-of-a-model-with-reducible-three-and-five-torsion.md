# Four possible j-invariants when three- and five-torsion are both reducible

Let $W/\mathbb Z$ be a Weierstrass equation with $\Delta(W)\ne0$. If the torsion irreducibility predicates fail at both 3 and 5, then $c_4(W)^3/\Delta(W)$ lies in $\{-25/2,-349938025/8,-121945/32,46969655/32768\}\subset\mathbb Q$. The statement does not impose semistability or claim a classification of all rational isogenies.

## Conventions

Write $E$ for the equation $W$ over $\mathbb Q$. For each $p\in\{3,5\}$ the predicate concerns the action of
$\operatorname{Gal}(\overline{\mathbb Q}/\mathbb Q)$ on $E[p]$ over $\mathbb F_p$. By the
[pinned invariant-submodule criterion](https://github.com/facebookresearch/atlas-lean/blob/099efaa6aabe39c8022e0f67e7f37ca1c8b8e7c0/MathlibExt/AlgebraicGeometry/EllipticCurve/PointGaloisAction.lean#L137-L165),
irreducibility means that $E[p]\ne 0$ and every invariant subspace is either zero or all of $E[p]$.

## Depends on

- [Geometric torsion points](../../torsion-and-galois-representations/galois-action-on-torsion-points/torsion-pts.md)
- [Galois action on elliptic-curve torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Submodules and subspaces](../../../../Algebra/modules/submodule.md)

## Proof depends on

- [The $j$-invariant of a Weierstrass equation over a field](j-invariant-over-a-field.md)
- [A rational prime-degree isogeny from reducible torsion](prime-isogeny-from-reducible-torsion.md)
- [A rational $15$-isogeny from rational $3$- and $5$-isogenies](fifteen-isogeny-from-three-and-five.md)
- [The point of $X_0(15)$ attached to a rational cyclic isogeny](rational-fifteen-isogeny-point.md)
- [The noncuspidal rational $j$-values on $X_0(15)$](noncuspidal-j-values-on-x0-15.md)

## Sources

- ATLAS, [the integral-model predicate](https://github.com/facebookresearch/atlas-lean/blob/b08d95e3d4e70247cfde5c0757650ae99371b8dc/library/MathlibExt/AlgebraicGeometry/EllipticCurve/ResidualModularity.lean#L141-L145) and [its invariant-submodule formulation](https://github.com/facebookresearch/atlas-lean/blob/b08d95e3d4e70247cfde5c0757650ae99371b8dc/library/tests/MathlibExtTest/AlgebraicGeometry/EllipticCurve/ResidualModularity.lean#L33-L44).
- The Mathlib community, *Mathlib*, [change of coefficients for $c_4$ and $\Delta$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/AlgebraicGeometry/EllipticCurve/Weierstrass.lean#L261-L274).
- F. Najman, *Torsion of rational elliptic curves over cubic fields and sporadic points on $X_1(n)$*, Math. Res. Lett. 23 (2016), [arXiv:1211.2188v4](https://arxiv.org/abs/1211.2188v4), §3, proof of Theorem 2, p. 6, display after (7) (the four values for a rational $15$-isogeny).
- Anthropic, [WeierstrassCurve.fifteenIsogenyClassification](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_fifteenIsogenyClassification.lean#L8) (not read; unverified).
- Anthropic, [the proof route](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md) (not read; unverified).

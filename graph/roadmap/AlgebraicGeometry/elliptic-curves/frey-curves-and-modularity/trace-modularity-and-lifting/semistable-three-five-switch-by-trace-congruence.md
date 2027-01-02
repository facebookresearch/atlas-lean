# A semistable 3–5 switch by congruence of traces

For a semistable $W/\mathbb Z$ with $\Delta(W)\ne0$ and irreducible 5-torsion there exists a semistable integral model $W'$ with $\Delta(W')\ne0$, irreducible 3-torsion, and $5\mid a_\ell(W')-a_\ell(W)$ for every prime $\ell\ne5$ good on both models. The conclusion about these models is stated as a trace congruence, not as a 5-torsion isomorphism.

## Depends on

- [Frobenius traces](../../elliptic-curves-over-finite-fields/point-counts-and-frobenius-traces/frobenius-trace.md)
- [Galois action on elliptic-curve torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)

## Proof depends on

- [Isomorphic torsion and congruences of Frobenius traces](isomorphic-torsion-and-congruences-of-frobenius-traces.md)

## Expansion

As the 5-torsion of $W$ is irreducible, the linked page shows that the congruences of the traces hold exactly when the 5-torsion modules of $W$ and $W'$ are isomorphic. The next pieces are:

- an explicit family of curves whose 5-torsion is isomorphic to that of $W$. The [Rubin–Silverberg family](../../torsion-and-galois-representations/rubin-silverberg-families/klein-forms-and-the-rubin-silverberg-family/README.md) has pages for its equations; that its members have the same 5-torsion is to be added;
- a member of the family with irreducible 3-torsion, for which the page on the [3-division polynomial of the generic member](../../torsion-and-galois-representations/rubin-silverberg-families/the-3-division-polynomial-of-a-rubin-silverberg/rs-member-psi3-eval-ne-zero.md) is a first step;
- the semistability of a member with an integral model: at 5 by a choice of the parameter that is 5-adically close to $W$, and at the other primes from the action of the inertia groups on the 5-torsion.

## Conventions

Use the [pinned good-prime and integral-model trace conventions](https://github.com/facebookresearch/atlas-lean/blob/099efaa6aabe39c8022e0f67e7f37ca1c8b8e7c0/MathlibExt/AlgebraicGeometry/EllipticCurve/ResidualModularity.lean#L103-L116).

Semistability uses the [pinned integral-model predicate](https://github.com/facebookresearch/atlas-lean/blob/099efaa6aabe39c8022e0f67e7f37ca1c8b8e7c0/MathlibExt/AlgebraicGeometry/EllipticCurve/FreyCurve.lean#L55-L58).

For irreducibility use the [pinned invariant-submodule criterion](https://github.com/facebookresearch/atlas-lean/blob/099efaa6aabe39c8022e0f67e7f37ca1c8b8e7c0/MathlibExt/AlgebraicGeometry/EllipticCurve/PointGaloisAction.lean#L137-L165).

## Sources

- Anthropic, [WeierstrassCurve.threeFiveSwitchCurve](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_WeierstrassCurve_threeFiveSwitchCurve.lean#L16).
- Anthropic, [the proof route](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md).

# Frey irreducibility for an odd coordinate congruent to three modulo eight

For a Frey package with $a\equiv3\pmod8$, its rational Frey curve has nontrivial irreducible mod-$p$ torsion over $\overline{\mathbb Q}$ with the natural absolute Galois action. The congruence is in addition to the package normalization.

## Depends on

- [Frey package](../frey-curves/frey-package.md)
- [Rational Frey curve](../frey-curves/frey-curve.md)
- [Galois action on elliptic-curve torsion](../../torsion-and-galois-representations/galois-action-on-torsion-points/gal-rep.md)
- [Irreducibility criterion for Frey torsion](frey-torsion-and-cofixed-lines.md)

## Proof depends on

- [Integral Frey curve](../frey-curves/frey-curve-int.md)
- [Semistability of the integral Frey curve](../frey-curves/frey-is-semistable-model.md)
- [Trivial quotient by a stable line for reducible Frey torsion](reducible-frey-torsion-has-a-cofixed-line.md)

## Expansion

- Nonsplit multiplicative reduction of the Frey curve at $2$ for $a\equiv3\pmod8$.
- The Tate-curve description of $p$-torsion at a prime of nonsplit multiplicative reduction distinct from $p$, including the inertia action.
- Compatibility of the local action on $p$-torsion with the global point action restricted to a decomposition group above $2$.
- Absence of a nonzero trivial quotient of the local $p$-torsion module at $2$ in this residue class.

## Conventions

For the input carrier and the integral-to-rational comparison, see [Frey packages and their models](../trace-modularity-and-lifting/normalized-fermat-solutions-and-frey-curves.md).

For irreducibility use the [pinned invariant-submodule criterion](https://github.com/facebookresearch/atlas-lean/blob/099efaa6aabe39c8022e0f67e7f37ca1c8b8e7c0/MathlibExt/AlgebraicGeometry/EllipticCurve/PointGaloisAction.lean#L137-L165).

## Sources

- Anthropic, [FreyPackage.Mazur_Frey_of_a_mod_eight](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Theorems/Thm_FreyPackage_Mazur_Frey_of_a_mod_eight.lean#L12-L14).
- Anthropic, [the proof route](https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/PROOF-PATH.md).

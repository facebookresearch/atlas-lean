# Finite-index subgroups of local field units are open

If $K$ is a characteristic-zero non-archimedean local field in the valuative model, every subgroup of finite index in $K^\times$ is open.

## Proof sketch

Let $H$ have finite index $d\ge1$. The field unit group is abelian, so $K^\times/H$ is a finite group of order $d$. Lagrange's theorem gives $x^d\in H$ for every $x\in K^\times$. The deep integer-power theorem puts an open principal-unit subgroup inside the $d$-th powers, and hence inside $H$. Taking the union of its cosets proves openness.

## Depends on

- [Non-archimedean local fields in the valuative model](valuative-nonarchimedean-local-field.md)

## Proof depends on

- [Positive integer powers have a deep principal-unit image](deep-positive-integer-principal-unit-image.md)
- [Principal-unit neighborhoods are open in the field units](principal-unit-neighborhoods-open-in-field-units.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../../../../GroupTheory/group-basics/lagrange-theorem.md)

## Sources

- Mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [checked source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LocalField/Basic.lean#L45), IsNonarchimedeanLocalField and its complete DVR integer-ring instances; exact declaration, hypotheses and proof read.
- ATLAS existing native principal-unit power proofs — [checked source](https://github.com/facebookresearch/atlas-lean/blob/9d17044a283736277972f0aca369fd5b69f487de/MathlibExt/RingTheory/DiscreteValuationRing/PrincipalUnitsPow.lean#L219), IsDiscreteValuationRing.map_pow_principalUnits_eq, with its Hensel proof at lines126–214; only the ideal-indexed integer theorem is used.

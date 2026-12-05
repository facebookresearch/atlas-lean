# Finite local Tate vanishing reduces to prime-order groups

If a Bousfield localization has zero local Tate construction for every prime-order
cyclic group, it has zero local Tate construction for every finite group.

## Proof sketch

Norm transitivity gives extension closure, so a central cyclic subgroup induction proves
the p-group case. After p-localization, the transfer of the unit from a Sylow subgroup
has augmentation equal to its prime-to-p index and is therefore invertible by the
basepoint unit lemma. Restriction/transfer then reduces to the Sylow case. Vary p to
recover the integral statement.

## Depends on

- [Local Tate vanishing is equivalent to a split transfer](localized-tate-unit-transfer-criterion.md)

## Proof depends on

- [A cohomology class invertible at the basepoint is a unit](../chromatic-comparison-lemmas/chromatic-layers-and-coefficients/cohomology-unit-at-basepoint.md)

## Sources

- D. Clausen and A. Mathew, A short proof of telescopic Tate vanishing, Proceedings of the AMS 145 (2017), 5413–5417 — [checked edition](https://arxiv.org/abs/1608.02063v2), Lemma 2.4, p. 3, with its cited published Kuhn 2004Lemmas2.7–2.8.

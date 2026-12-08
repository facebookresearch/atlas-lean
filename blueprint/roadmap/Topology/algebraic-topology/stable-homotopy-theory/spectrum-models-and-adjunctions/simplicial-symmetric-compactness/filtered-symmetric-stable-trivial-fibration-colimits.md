# Filtered colimits preserve symmetric stable trivial fibrations

For every ordinary U-small filtered diagram of arrows in the HSS simplicial symmetric-spectrum model, if each arrow is a stable trivial fibration, its ordinary colimit arrow is a stable trivial fibration.

## Proof sketch

Take the arrow colimit levelwise using HSS Proposition 1.2.10. By HSS
Lemma 3.4.5 each component arrow is a trivial Kan fibration at each spectrum
level, and the filtered-closure theorem for trivial Kan fibrations applies
at that level. The converse direction of HSS Lemma 3.4.5 then yields a stable
trivial fibration. There is no condition on the transition maps.

## Depends on

- [The stable model structure on symmetric sphere spectra](../../stable-structure/homotopy-groups-and-t-structures/symmetric-sphere-stable-model-structure.md)

## Proof depends on

- [Stable trivial fibrations of symmetric spectra are level trivial](symmetric-stable-trivial-fibrations-are-level-trivial.md)
- [Filtered colimits preserve trivial Kan fibrations](filtered-colimits-of-trivial-kan-fibrations.md)

## Expansion

Compare the level colimit arrows and apply the finite lifting test.

## Sources

- M. Hovey, B. Shipley and J. Smith, [*Symmetric spectra*](https://doi.org/10.1090/S0894-0347-99-00320-3), J. Amer. Math. Soc. 13 (2000), 149–208, Proposition 1.2.10, p. 156, and Lemma 3.4.5, p. 181.
- Denis-Charles Cisinski, *Higher Categories and Homotopical Algebra*, Cambridge University Press (2019), [corrected author edition, July 30, 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf), Lemma 3.1.24, p. 85, for the filtered colimit of level arrows.

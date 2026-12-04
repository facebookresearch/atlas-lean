# The ring-homology criterion for an infinite smash

Let \(f:\mathbb S\to X\), let \(T_f=\operatorname{hocolim}_{r\ge0}X^{\wedge r}\), and let \(E\) be a unital homotopy ring spectrum. The following are equivalent: \(E\wedge T_f\simeq0\); the sphere-to-\(E\wedge T_f\) map induced by the unit and \(f^{\wedge r}\) is null; \(\eta_E\wedge f^{\wedge r}\) is null for some \(r>0\); and \(1_E\wedge f^{\wedge r}\) is null for some \(r>0\).

## Proof sketch

If the colimit is zero, its sphere class is zero. Compactness of the sphere makes a nullhomotopy occur at a finite stage. Multiplication in E factors \(1_E\wedge f^{\wedge r}\) through \(1_E\wedge\eta_E\wedge f^{\wedge r}\), so unit nullity implies nullity of the E-smashed map. Finally, once that map is null, every transition over a sufficiently long block of the E-smashed tower is null, making all homotopy groups of the homotopy colimit zero. This proof only uses a unital homotopy multiplication, not a coherent commutative structure.

## Depends on

- [infinite smash of a class](../../chromatic-localization-and-calculation/chromatic-methods/smash-products-and-localizations/infinite-smash-of-a-class.md)
- [homotopy ring spectra](../../../stable-homotopy-theory/homotopy-ring-spectra.md)

## Proof depends on

- [Canonical finite-spectrum compactness](../../../stable-homotopy-theory/duality-and-compactness/finite-spectrum-compactness.md)
- [stable homotopy groups](../../../stable-homotopy-theory/stable-homotopy-groups.md)

## Sources

- M. J. Hopkins and J. H. Smith, Nilpotence and stable homotopy theory II, Annals of Mathematics 148 (1998), 1–49. — [checked source](https://doi.org/10.2307/120991), Lemma 2.4 and its full proof, printed p. 16; equation (2.3), printed p. 15.

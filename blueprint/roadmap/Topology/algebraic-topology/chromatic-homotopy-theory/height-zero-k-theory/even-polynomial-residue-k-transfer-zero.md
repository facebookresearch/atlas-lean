# The even polynomial residue transfer is null on K-theory

For alpha:P_L->HL, the restriction-of-scalars map alpha_*:K(HL)->K(P_L) is null as a map of connective spectra.

## Proof sketch

The residue cofiber sequence gives a natural exact endofunctor cofiber sequence Sigma^2 identity->identity->T on Perf(P_L), where T=alpha_* alpha^*. Suspension parity and native additivity give K(T)=identity-identity=0. With beta:HL->P_L the coefficient section, alpha^* beta^*=identity, so alpha_*=T beta^* on perfect categories. Its K map is consequently null. No unital ring-map structure on this transfer is claimed.

## Depends on

- [Rational degree-two polynomial algebras](../../stable-homotopy-theory/spectral-structures-and-cohomology/spectral-algebra/structured-ring-spectra/ring-and-module-constructions/rational-degree-two-polynomial-algebra.md)
- [Algebraic K-theory of an associative ring spectrum](../../../../CategoryTheory/higher-categories/algebraic-k-theory/stable-categorical-k-theory/categorical-k-invariants/k-theory-of-ring-spectra.md)

## Proof depends on

- [The rational polynomial residue is a two-cell module](../../stable-homotopy-theory/spectral-structures-and-cohomology/spectral-algebra/structured-ring-spectra/ring-and-module-constructions/rational-polynomial-residue-module.md)
- [Suspension acts by its parity on connective K-theory](../../../../CategoryTheory/higher-categories/algebraic-k-theory/stable-categorical-k-theory/k-theory-suspension-parity.md)
- [Native Waldhausen infinity-category additivity](../../../../CategoryTheory/higher-categories/algebraic-k-theory/exact-categories-and-s-constructions/waldhausen-infinity-additivity.md)

## Sources

- R. Burklund, T. M. Schlank and A. Yuan, The chromatic Nullstellensatz, accepted for Annals of Mathematics — [source edition](https://arxiv.org/abs/2207.09929v1), Full last half ofProposition9.12 proof, p89, the endofunctor cofiber/additivity and alpha_* factorization.

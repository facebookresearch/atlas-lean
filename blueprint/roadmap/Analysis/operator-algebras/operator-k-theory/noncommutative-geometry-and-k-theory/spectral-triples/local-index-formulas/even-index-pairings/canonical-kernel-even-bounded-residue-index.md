# The bounded even residue index after canonical kernel repair

For canonical even noninvertible residue data with separable H, choose even n≥2 with n>d+1. Let U be the forced unitization and let e be an idempotent matrix over the original coefficient algebra. Its coefficient image $\iota(e)=(0,e)$ is an idempotent over U. The normalized pairing $P_{\Phi^K}(\iota(e))$ equals the Fredholm compression index of $F_K=D_K|D_K|^{-1}$ with $\rho(e)=\operatorname{diag}(e,0)$ and the repaired grading. The pairing uses the unit of U in its initial e−I/2 correction. The coefficient inclusion is nonunital, so this formula is evaluated on U.

## Proof sketch

Apply the normalized pairing on the actual unital represented algebra U. Choose p≥1 with d<p<n and apply the positive-scale Schatten factorization to the canonical repaired datum. The repaired residue/Fredholm comparison supplies a finite coboundary on U, whose pairing vanishes there. The normalized Fredholm index theorem evaluates iota(e). The unital representation on U restricts on the original coefficient to rho, giving exactly the displayed bounded compression.

## Depends on

- [Residue data with a canonical finite kernel](../kernel-repair/noninvertible-residue-datum.md)
- [The forced unitized two-copy representation](../kernel-repair/unitized-two-copy-representation.md)
- [The finite normalized even periodic pairing](../../../cyclic-cohomology/normalized-periodic-pairings/normalized-even-periodic-pairing.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [Periodic coboundaries have zero normalized even pairing](../../../cyclic-cohomology/normalized-periodic-pairings/normalized-even-pairing-coboundaries.md)
- [The normalized even Fredholm pairing is the compression index](../../../cyclic-cohomology/normalized-periodic-pairings/normalized-even-fredholm-index-pairing.md)
- [The canonical repaired residue has its repaired Fredholm representative](../phase-transgressions/canonical-kernel-residue-character-comparison.md)
- [Schatten factorization of a positive smoothing bound](../phase-calculus/positive-scale-schatten-factorization.md)

## Expansion

- Construct and compare the normalized diagonal-coefficient Hochschild chains, scalar cochains and b,B maps in the actual held models.
- Compare matrix amplification, finite-cochain evaluation and the specific Chern-chain/transgression formulas; retain the generic HH hold and all genuine stable-idempotent inputs.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition6.4, Examples6.5–6.6 and Theorem7.13, pp.107–108,116; normalized pairing Theorem2.27(b), pp.82–83.

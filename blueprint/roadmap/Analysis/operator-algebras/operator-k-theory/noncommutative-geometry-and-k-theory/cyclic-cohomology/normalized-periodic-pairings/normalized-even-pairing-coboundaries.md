# Periodic coboundaries have zero normalized even pairing

For every finite normalized odd tuple Q and every matrix idempotent e, $P_{(b+B)Q}(e)=0$. Thus P_phi(e) depends only on the finite periodic cohomology class of phi.

## Proof sketch

Pair the closed idempotent chain with the coboundary, or check the coefficients directly. At positive degree2m, bQ_(2m−1)(e−I/2,e,...,e)=Q_(2m−1)(I,e,...,e)/2, while BQ_(2m+1) gives (2m+1)Q_(2m+1)(I,e,...,e). The coefficient recurrence c_m/2+(2m−1)c_(m−1)=0 cancels every term, including BQ_1(e) at degree zero. Matrix extension commutes with b and B.

## Depends on

- [The finite normalized even periodic pairing](normalized-even-periodic-pairing.md)
- [Coefficient Hochschild cochains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [The normalized idempotent chain is a mixed cycle](normalized-idempotent-chern-chain-cycle.md)
- [Matrix compatibility of normalized mixed cochains and residues](normalized-matrix-mixed-and-residue-compatibility.md)

## Expansion

- Construct and compare the normalized diagonal-coefficient Hochschild chains, scalar cochains and b,B maps in the actual held models.
- Compare matrix amplification, finite-cochain evaluation and the specific Chern-chain/transgression formulas; retain the generic HH hold and all genuine stable-idempotent inputs.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem2.27(b), pp.82–83; exact coefficient convention.
- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Proposition1.1 recurrence, author p.4; direct dual calculation.

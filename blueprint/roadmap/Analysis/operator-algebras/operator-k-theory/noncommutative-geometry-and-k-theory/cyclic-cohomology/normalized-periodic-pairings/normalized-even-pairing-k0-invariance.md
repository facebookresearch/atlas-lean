# The normalized even pairing descends to algebraic K0

For a finite normalized even (b,B)-cocycle phi, the value P_phi(e) is invariant under stable equivalence of matrix idempotents and additive under block sums. It therefore defines a homomorphism from algebraic K0(A) to C, depending only on the periodic cohomology class of phi.

## Proof sketch

The Chern-chain transgression makes the pairing constant along finite-coefficient polynomial idempotent paths, because phi is closed. After doubling, diag(g,g^−1) is joined to the identity by a product of elementary matrices with their off-diagonal coefficients scaled by t; this proves stable similarity invariance. For supported matrices x,y with xy=e and yx=f, the involution with blocks (I−e,x;y,I−f) conjugates diag(e,0) to diag(0,f), giving projective-module equivalence. Matrix trace loops give block-sum additivity and a zero block contributes zero. The classical K0 comparison identifies this stable idempotent Grothendieck relation. No arbitrary continuous homotopy on an unspecified algebra topology is used.

## Depends on

- [The finite normalized even periodic pairing](normalized-even-periodic-pairing.md)
- [Quillen ring K-theory has the classical K0 and K1](../../../../../../RingTheory/algebraic-k-theory/constructions/quillen-classical-low-group-comparison.md)
- [Coefficient Hochschild cochains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)

## Proof depends on

- [The coefficientwise idempotent Chern-chain transgression](idempotent-chern-chain-homotopy.md)
- [Periodic coboundaries have zero normalized even pairing](normalized-even-pairing-coboundaries.md)
- [Matrix compatibility of normalized mixed cochains and residues](normalized-matrix-mixed-and-residue-compatibility.md)

## Expansion

- Construct and compare the normalized diagonal-coefficient Hochschild chains, scalar cochains and b,B maps in the actual held models.
- Compare matrix amplification, finite-cochain evaluation and the specific Chern-chain/transgression formulas; retain the generic HH hold and all genuine stable-idempotent inputs.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem2.27(b) and Remark2.29, pp.82–83.
- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Idempotent homotopy Proposition1.3, author p.5; coefficientwise use.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), Stable idempotent/module pairing comparison, III§3 Lemma1 and Proposition2, pp.229–230.

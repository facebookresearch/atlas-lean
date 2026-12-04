# The residue sequence is a finite periodic cocycle

The scalar residue sequence has Phi_p=0 for p>d and satisfies bPhi_p+B Phi_(p+2)=0 in its nonnegative parity degrees; in odd parity it also satisfies B Phi_1=0. It therefore defines a finite normalized periodic cohomology class in the specified b+B model.

## Proof sketch

Residue is complex linear, so it commutes with the finite sums and scalar coefficients defining b and B. Apply the even or odd meromorphic identity, including the odd lowest term. If p>d, bracket holomorphy gives Re s>(d−p)/2, hence a neighborhood of zero with no residue. This proves finite support. The scalar/germ coefficient comparison and finite-tuple totalization must still be realized in the held native model.

## Depends on

- [The spectral residue cochain](spectral-residue-cocycle.md)
- [The normalized periodic (b,B) cochain model](../../../cyclic-cohomology/fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)

## Proof depends on

- [The even meromorphic cocycle identity](even-meromorphic-cocycle-identity.md)
- [The odd meromorphic cocycle identity](odd-meromorphic-cocycle-identity.md)
- [Holomorphy and continuation of multiple zeta brackets](../multiple-zeta-brackets/multiple-zeta-holomorphy-and-continuation.md)
- [The residue is additive](../../../../../../complex-analysis/cauchy-theory/residues/residue-add.md)
- [The residue is homogeneous](../../../../../../complex-analysis/cauchy-theory/residues/residue-smul.md)
- [Residue eq zero of eventually differentiable At](../../../../../../complex-analysis/cauchy-theory/residues/residue-eq-zero-of-eventually-differenti.md)

## Expansion

- Finish the held coefficient model and its scalar-residue b/B comparison, then assemble the finite parity tuple in the existing normalized periodic model.
- Retain both finite support p>d and the odd lowest-degree B relation; no Fredholm-index or periodic K-pairing comparison follows solely from this cocycle theorem.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), §5.2 finite support and residue cocycle, p.105.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), III §1 Definition5 and the Hochschild coboundary, p.192; coefficient model reused with its existing construction hold.

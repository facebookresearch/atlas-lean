# The spectral residue cochain

For the specified invertible data, define the scalar residue cochain componentwise by Phi_p(a_0,…,a_p)=Res_(s=0)Psi_p(a_0,…,a_p;s). In even degree zero, Phi_0(a_0)=Res_(s=0)[GammaEuler(s)Tr(Gamma a_0 Delta^−s)]. Positive-degree components vanish on a unit inserted in a noninitial slot.

## Construction

Each scalar tuple value is a meromorphic function, so its residue is defined independently of values assigned at a pole. The degree-zero gamma factor stays inside the residue. Linearity of residue sends the V-valued multilinear cochains to scalar multilinear cochains; the required coefficient/differential comparison remains part of the held model debt. No noninvertible kernel correction or K-theory pairing is asserted here.

## Depends on

- [The meromorphic spectral cochain](meromorphic-residue-cochain.md)
- [Residue of a function at a point](../../../../../../complex-analysis/cauchy-theory/residue-theorem/residue.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)

## Proof depends on

- [The residue is additive](../../../../../../complex-analysis/cauchy-theory/residues/residue-add.md)
- [The residue is homogeneous](../../../../../../complex-analysis/cauchy-theory/residues/residue-smul.md)

## Expansion

- Apply the existing complete-codomain scalar residue operations to the meromorphic coefficient model, and identify the resulting scalar cochains with the held Hochschild realization.
- Keep the gamma pole in degree zero; this invertible-data construction supplies no kernel-repair or pairing theorem.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), §5.2 residue construction and Remark5.7, pp.105–106.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), III §1 Definition5 and the Hochschild coboundary, p.192; coefficient model reused with its existing construction hold.

# Matrix compatibility of normalized mixed cochains and residues

For a unital complex algebra A, the normalized matrix trace $\operatorname{Tr}_{r,*}:C_\bullet(M_r(A))\to C_\bullet(A)$, formed by summing cyclic index loops, commutes with the diagonal normalized chain b and B. Its dual is the existing matrix extension $\varphi\mapsto\varphi_r$, which preserves noninitial-unit normalization and commutes with the cochain b and B. For a residue cochain, matrix extension commutes with the scalar residue and gives the cochain of the matrix-amplified spectral datum.

## Proof sketch

Expand the matrix index loops. Matrix multiplication contracts the adjacent indices in b; the inserted identity contracts its two indices in B, with the same cyclic signs. A noninitial identity entry is either zero or the scalar unit and vanishes in the normalized cochain. The operator trace on the finite direct sum is the same cyclic index sum, and residue is linear over this finite sum. These are diagonal-coefficient normalized maps, not a B operator on arbitrary bimodule coefficients.

## Depends on

- [Matrix extensions of cyclic cochains](../cyclic-matrix-extension.md)
- [The normalized periodic (b,B) cochain model](../fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)
- [Coefficient Hochschild cochains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [Finite matrix amplification of spectral residue data](../../spectral-triples/local-index-formulas/differential-calculus/spectral-data-matrix-amplification.md)
- [The spectral residue cochain](../../spectral-triples/local-index-formulas/residue-cocycles/spectral-residue-cocycle.md)

## Proof depends on

- [Normalized Hochschild chains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/normalized-hochschild-chain-complex.md)

## Expansion

- Construct and compare the normalized diagonal-coefficient Hochschild chains, scalar cochains and b,B maps in the actual held models.
- Compare matrix amplification, finite-cochain evaluation and the specific Chern-chain/transgression formulas; retain the generic HH hold and all genuine stable-idempotent inputs.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition2.13 normalized b,B, pp.78–79; matrix K-pairing conventions, Theorem2.27/Remark2.29, pp.82–83.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), Matrix trace extension in III§1 Proposition8, p.195; III§3, p.229.
- Ezra Getzler and András Szenes, On the Chern character of a theta-summable Fredholm module, Journal of Functional Analysis84(2)(1989),343–357, DOI10.1016/0022-1236(89)90102-x — [source edition](https://sites.northwestern.edu/getzler/files/2019/08/char.pdf), Normalized diagonal chains, author pp.1–2, and matrix traces in section1, author pp.3–5; the chain-map identities are the finite cyclic-index calculation with these b,B formulas.

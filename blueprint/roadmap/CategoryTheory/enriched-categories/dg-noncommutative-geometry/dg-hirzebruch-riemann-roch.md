# DG Hirzebruch–Riemann–Roch

For a proper DG k-algebra A and perfect right modules M,N, the image of χ(RHom_A(M,N))
under the canonical map ℤ→k equals ⟨eu(N),eu(M)^∨⟩∈k. Here χ is the integer alternating
sum of finite-dimensional cohomology dimensions. The equality recovers that integer as a
scalar only when the characteristic permits it.

## Proof sketch

Use RHom_A(M,N)≃N⊗^L_A D_A(M), the bimodule convolution formula, and eu(D_A(M))=eu(M)^∨.
For a perfect k-complex its Euler class is its ordinary Euler characteristic.

## Depends on

- [Proper DG categories](proper-dg-category.md)
- [The categorical Euler character](categorical-euler-character.md)
- [The proper DG Hochschild pairing](hochschild-mukai-pairing.md)

## Proof depends on

- [Double duality for perfect DG modules](perfect-dg-module-double-dual.md)
- [The bimodule convolution formula](bimodule-hochschild-convolution.md)
- [Opposite-algebra duality on Hochschild chains](hochschild-opposite-duality.md)
- [Additivity of the DG Euler character](euler-character-additivity.md)

## Sources

- Dmitri Shklyarov, Hirzebruch–Riemann–Roch-type formula for DG algebras, Proceedings London Mathematical Society 106 (2013), 1–32 — [checked edition](https://doi.org/10.1112/plms/pds034), Theorem 3.5 andformula 3.9; introductionTheorem 3.

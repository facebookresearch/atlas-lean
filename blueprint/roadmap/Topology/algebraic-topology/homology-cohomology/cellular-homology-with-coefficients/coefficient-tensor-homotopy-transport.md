# The coefficient tensor dictionary transports the given chain homotopies

For every abelian G, the additive coefficient functor K↦K⊗Z G sends a specified chain homotopy equivalence of nonnegative integral chain complexes to a chain homotopy equivalence with the given maps tensored with idG. Each homotopy component is the original component tensored with idG.

## Proof sketch

Apply the pointwise additive tensor functor to f,g and their two homotopies. The chain equations and dH+Hd identities are preserved because the tensor functor preserves sums and compositions. The coefficient-chain dictionary identifies these actual maps with the ordinary coefficient chain maps. No exactness or flatness of G is assumed; degreewise split sequences are used separately for relative complexes.

## Depends on

- [Singular chains with coefficients and the tensor dictionary](coefficient-chain-tensor-dictionary.md)

## Proof depends on

- [Additive functors transport the given homotopy equivalence](../../../../CategoryTheory/homological-algebra/homotopy-and-derived-categories/additive-functor-homotopy-equivalence-transport.md)

## Sources

- mathlib4 at exact fc4f59e pin — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Homotopy.lean), mapHomotopy and mapHomotopyEquiv, lines850–879, applied to the additive (-⊗Z G) coefficient functor.

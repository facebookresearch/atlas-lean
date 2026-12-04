# Kunneth with free coefficient homology

For a commutative ring R and spaces X,Y whose homology with R coefficients is free in every degree, the cross product identifies H_n(X×Y;R) with the direct sum of H_i(X;R) tensor_R H_j(Y;R) for i+j=n. The same reduced tensor calculation applies to based CW smash powers.

## Proof sketch

The nonnegative free singular chain complexes split into their free homology groups and contractible summands: split C_0 onto H_0, then inductively split cycles and boundaries using projectivity. Tensoring those splittings computes the homology, and Eilenberg–Zilber identifies the product chain complex. The relative quotient gives the reduced smash version.

## Depends on

- [Singular chain complex functor](../singular-chain-complex-functor.md)

## Proof depends on

- [Eilenberg-Zilber theorem: the singular chain complex of X × Y is chain homotopy equivalent to C(X) ⊗ C(Y)](../eilenberg-zilber-theorem.md)
- [The homology sequence of a pair with coefficients](../singular-homology/homology-exact-sequences/homology-les-pair-coefficients.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Proposition 3C.8 proof and §3.B, the free-homology Kunneth input.

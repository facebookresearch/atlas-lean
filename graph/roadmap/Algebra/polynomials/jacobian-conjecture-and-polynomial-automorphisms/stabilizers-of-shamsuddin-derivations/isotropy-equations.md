# Coordinate equations for the isotropy group of a Shamsuddin derivation

Let $K$ be a field of characteristic zero, $n\ge 1$ an integer and $R=K[X,Y_1,\ldots,Y_n]$.
Let $d$ be the Shamsuddin derivation with $d(X)=1$ and $d(Y_i)=a_i(X)Y_i+b_i(X)$,
where $a_i,b_i\in K[X]$ and the $a_i$ may repeat.

The group of $K$-algebra automorphisms of $R$ acts on the $K$-linear derivations by
$\rho\cdot D=\rho\circ D\circ\rho^{-1}$. The **isotropy group** of $d$ is its stabilizer
for this action. Take a $K$-algebra automorphism $\rho$ and write $P=\rho(X)$ and
$Q_i=\rho(Y_i)$. The following conditions are equivalent:

1. $\rho\circ d\circ\rho^{-1}=d$.
2. $\rho\circ d=d\circ\rho$.
3. The coordinate images satisfy

    $$
    d(P)=1,\qquad d(Q_i)=a_i(P)Q_i+b_i(P)\quad(1\le i\le n).
    $$

The automorphism fixes $K$ pointwise. No simplicity assumption is needed.

## Depends on

- [Shamsuddin derivations and simplicity](shamsuddin-derivation.md)
- [Stabilizer of a point under a group action](../../../../GroupTheory/permutation-groups/group-actions/stabilizer-group-action.md)
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for substitution in the coordinate polynomials.

## Proof depends on

- [Leibniz rule for iterated derivations](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/iterated-leibniz-rule/iterate-mul.md), at the first iterate.
- [Multivariate polynomials](../../multivariate-polynomials-and-their-coefficients/polynomial-coefficient-tests/polynomials-with-an-arbitrary-variable-set.md), as finite sums of monomials.

## Expansion

Separate the action on derivations from the test for commutation on generators.

## Sources

The coordinate test is derived here. The conjugation convention is that of
[Bertoncello and Levcovitz](README.md#sources) (not read; unverified).

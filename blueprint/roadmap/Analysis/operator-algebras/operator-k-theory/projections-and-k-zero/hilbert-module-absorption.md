# Absorption of a countably generated Hilbert module

For a complex C*-algebra B and a countably generated complete right Hilbert B-module E,
there is an adjointable B-linear unitary $E\oplus H_B\cong H_B$, where
$H_B=\ell^2(\mathbb N)\otimes B$ is the standard module. B may be nonunital and need not
be sigma-unital.

## Proof sketch

Regard E as a Hilbert module over the forced unitization with its original norm. The
compact weighted-generator map has dense range and T*T has dense range. Define U on
ran((T*T)^(1/2)) by U((T*T)^(1/2)xi)=Txi; equality of coefficient inner products makes
it an isometry, and the two dense ranges extend it to a surjective adjointable unitary.
Restrict U and its inverse to the closed ideal-B spans, recovering E⊕H_B and H_B with
their original norms. This constructs the particular unitary rather than assuming a
polar decomposition for an arbitrary module operator.

## Depends on

- [C-star modules with a specified norm](../../gns-construction/hilbert-cstar-modules-and-weights/norm-compatible-right-cstar-modules.md)
- [Is Countably Generated](../../../not-yet-classified/generation/is-countably-generated.md)
- [Standard](../../../not-yet-classified/standard/standard.md)

## Proof depends on

- [A Hilbert module over the unitized coefficient algebra](../hilbert-module-unitization.md)
- [The compact weighted map in Hilbert-module absorption](weighted-absorption-map.md)
- [Exists right factor](../../../not-yet-classified/factorization/exists-right-factor.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Theorem 13.6.2 and full proof, printed p. 112.

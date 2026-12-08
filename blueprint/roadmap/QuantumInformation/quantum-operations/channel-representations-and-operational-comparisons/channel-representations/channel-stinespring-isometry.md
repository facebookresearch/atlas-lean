# Finite channel Stinespring isometries

For a quantum channel Phi:B(X)→B(Y) on nonzero finite-dimensional complex Hilbert
spaces, there is an isometry V:X→Y tensor Z with dim(Z)=rank(J(Phi)) and
Phi(W)=Tr_Z(VWV*) for all W. Conversely this isometry/partial-trace form is a channel. J
is the unnormalized Choi operator on Y tensor X.

## Proof sketch

Construct the isometry from a minimal Kraus family and use its completeness relation
V*V=I. Conversely conjugation by an isometry and partial trace are completely positive
and preserve trace. The source gives equality with the Choi-rank environment size.

## Depends on

- [Quantum channel](../../quantum-channel.md)
- [Choi matrix of a complex-linear matrix map](../../../../Analysis/not-yet-classified/choi/choi-matrix.md)

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018, author copy — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Corollary 2.27(3)–(6), printed p. 89.

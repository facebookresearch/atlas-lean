# Unitary ancilla dilation of an enlarged-output channel

For nonzero finite-dimensional complex Hilbert spaces A,B and a channel Phi:B(A)→B(A⊗B), there exist a nonzero finite-dimensional environment E, unit vectors b0∈B and e0∈E, and a unitary U on A⊗B⊗E such that for every rho∈B(A), Phi(rho)=Tr_E[U(rho⊗|b0⟩⟨b0|⊗|e0⟩⟨e0|)U*]. Conversely every such formula defines a channel.

## Proof sketch

Choose the finite Stinespring isometry V:A→A⊗B⊗E. Its environment has positive dimension because the input/output spaces are nonzero and the map preserves trace. Fix unit b0,e0; the initialized subspace {x⊗b0⊗e0} and V(A) have the same dimension. Extend their corresponding orthonormal bases to bases of A⊗B⊗E and let U map one full basis to the other. This gives the displayed formula. Conversely pure-state initialization is an isometry, U is unitary and the partial trace is CP/trace-preserving, so the isometric Stinespring converse gives a channel.

## Depends on

- [Finite channel Stinespring isometries](channel-stinespring-isometry.md)
- [Quantum channel](../quantum-channel.md)

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018, author copy — [source edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Corollary2.27, isometric channel representation, printed pp.89–90.

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018, author copy — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Corollary2.27, isometric channel representation, printed pp.89–90.

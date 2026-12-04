# The Fawzi–Renner recovery bound

For any density matrix ρ_ABC on finite-dimensional complex systems, there is a CPTP
map R:B(H_B)→B(H_B⊗H_C) with F(ρ_ABC,(id_A⊗R)(ρ_AB))≥2^{-I(A:C|B)_ρ/2}. Fidelity is the
root convention ||√ρ√σ||₁ and entropy is in bits. The recovered state need not itself be
an exact quantum Markov state.

## Proof sketch

Use typical spectral projectors on B^n and (BC)^n, the subexponential-postselection
relative-entropy bound, and the relative-entropy/fidelity inequality. Resolve projectors
by the sandwich/identity-resolution identities; the permutation-invariant unitary
reduction removes polynomial factors to produce a one-copy recovery map. This is an
existential map, not a claim that the unrotated Petz map works universally.

## Depends on

- [Quantum conditional mutual information](quantum-conditional-mutual-information.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)
- [Fidelity of positive semidefinite matrices](../density-matrices-and-fidelity/root-fidelity.md)

## Proof depends on

- [Typical subspace](../../quantum-shannon-theory/typical-subspace.md)
- [Relative entropy under subexponential postselection](relative-entropy-subexponential-postselection.md)
- [Relative entropy bounds fidelity and purification alignment](../quantum-relative-entropy/relative-entropy-fidelity-and-alignment.md)
- [The fidelity sandwich identity](fidelity-sandwich-identity.md)
- [Fidelity and a resolution of the identity](fidelity-resolution-of-identity-bound.md)
- [A unitary reduction for permutation-invariant fidelity](permutation-invariant-fidelity-unitary-reduction.md)

## Sources

- Omar Fawzi and Renato Renner, Quantum conditional mutual information and approximate Markov chains, Communications in Mathematical Physics 340 (2015), 575–611 — [checked edition](https://doi.org/10.1007/s00220-015-2466-x), Theorem 5.1, equations 102–103 and finite-dimensional proof, author-copy pp.15–18.

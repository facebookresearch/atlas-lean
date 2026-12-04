# The qubit teleportation identity

A Bell pair, a Bell-basis measurement on the input and sender’s half, and the four Pauli
corrections determined by two classical bits implement the identity channel on a qubit.
The Bell vectors are (|00⟩±|11⟩)/√2 and (|01⟩±|10⟩)/√2.

## Proof sketch

Expand the input vector against the four Bell measurement vectors; conditional on each
outcome the receiver gets the corresponding Pauli transform. The correction removes it,
and summing the four subnormalized branches gives the identity on every matrix.

## Depends on

- [Quantum channel](../quantum-channel.md)
- [Density matrices, pure states and reduced states](../../quantum-states-distances-and-entropy/density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018 — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Example 6.50, equations 6.327–6.331 and the stated identity-channel conclusion, pp.365–366.

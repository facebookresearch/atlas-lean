# The quantum capacity theorem

For a memoryless finite-dimensional complex channel Φ, the unassisted operational quantum
capacity is Q(Φ)=lim_{n→∞}I_c(Φ^⊗n)/n. The coherent information is maximized over block
input states; no additivity or universal one-use formula is asserted.

## Proof sketch

Use the entanglement-generation/quantum-code equivalence, the coherent-information
converse and the random quantum coding direct theorem. Apply the one-block theorem
to Φ^⊗n and regularize.

## Depends on

- [Quantum channel](../quantum-operations/quantum-channel.md)
- [Coherent information of a channel](channel-coherent-information.md)
- [Operational classical and quantum capacities](remaining-clauses-of-operational-capacity-definitions.md)

## Proof depends on

- [Typical subspace](typical-subspace.md)

## Expansion

- Entanglement-generation capacity and Watrous 8.53 coherent-information direct-coding theorem require individual support leaves

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018 — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Definition 8.42, Theorems 8.45–8.46, 8.53–8.55, especially 8.55 equation 8.416.

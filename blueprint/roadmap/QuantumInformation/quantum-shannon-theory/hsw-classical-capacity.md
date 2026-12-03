# The HSW classical capacity theorem

For a memoryless finite-dimensional complex channel Φ, its unassisted operational
classical capacity is C(Φ)=lim_{n→∞}χ(Φ^⊗n)/n. Codes and the error criterion are those of
the canonical operational definition; block entangled inputs are permitted.

## Proof sketch

The converse is the canonical Holevo/Fano argument. For achievability use the cq packing
theorem at rates below χ of a block channel, then treat each block as one use.
Superadditivity gives the regularized limit.

## Depends on

- [Quantum channel](../quantum-operations/quantum-channel.md)
- [The Holevo capacity of a channel](channel-holevo-capacity.md)
- [Operational classical and quantum capacities](remaining-clauses-of-operational-capacity-definitions.md)

## Proof depends on

- [Converse bounds for the capacities of a quantum channel](../quantum-operations/converse-bounds-for-the-capacities-of-a-quantum-channel.md)
- [Typical subspace](typical-subspace.md)

## Expansion

- Watrous 8.26 cq packing theorem and its Hayashi–Nagaoka/conditional-typical-projector inputs need individual leaves

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018 — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Theorem 8.27 and proof via Theorem 8.26, pp.490–495.

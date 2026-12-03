# Entanglement-assisted classical capacity

For a memoryless finite-dimensional complex channel Φ with unlimited shared entanglement
and no other assistance, C_E(Φ)=max_ρI(R:B)_{(id_R⊗Φ)(ψ_ρ)}, where ψ_ρ is any
purification of ρ. Equivalently this is max_ρ[H(ρ)+I_c(ρ,Φ)].

## Proof sketch

Use entanglement-assisted block coding and the additivity bound in the source. The
direct construction combines its noisy dense-coding/random-unitary code with the
purification; the converse bounds communicated classical mutual information.

## Depends on

- [Quantum channel](../quantum-operations/quantum-channel.md)
- [Coherent information of a channel](channel-coherent-information.md)
- [Quantum mutual information](classical-quantum-information/quantum-mutual-information.md)

## Proof depends on

- [The HSW classical capacity theorem](hsw-classical-capacity.md)

## Expansion

- Entanglement-assisted operational definition and Watrous 8.34–8.40 coding/additivity lemmas are not yet separate leaves

## Sources

- John Watrous, The Theory of Quantum Information, Cambridge University Press, 2018 — [checked edition](https://cs.uwaterloo.ca/~watrous/TQI/TQI.pdf), Definition 8.6 and Theorem 8.41, equation 8.260, pp.467, 517.

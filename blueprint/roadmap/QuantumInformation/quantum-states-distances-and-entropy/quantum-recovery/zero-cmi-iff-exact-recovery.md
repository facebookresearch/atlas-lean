# Zero conditional mutual information and exact recovery

For finite-dimensional complex ρ_ABC, I(A:C|B)_ρ=0 iff ρ_ABC is a short quantum Markov
chain. On the support of ρ_AB, the Petz formula for Tr_C with reference ρ_A⊗ρ_BC acts
as id_A⊗R_B→BC. A suitable product CPTP extension of the B-map gives this factorization on
the full carrier and recovers ρ_AB.

## Proof sketch

Write I(A:C|B) as relative-entropy loss under Tr_C and use Petz equality on the marginal
supports. The raw A-factor is compression by supp ρ_A, so the product formula is first
asserted only on that support. Extend the B-map to CPTP and tensor with id_A; this chosen
extension recovers ρ_AB. With the existing Umegaki definition in nats, the exact loss
identity is D_nats(ρABC||ρA⊗ρBC)−D_nats(ρAB||ρA⊗ρB)=(ln 2)I_bits; the equality criterion
is therefore unaffected.

## Depends on

- [Quantum conditional mutual information](quantum-conditional-mutual-information.md)
- [Short quantum Markov chains](short-quantum-markov-chain.md)

## Proof depends on

- [Equality in quantum relative-entropy data processing](petz-equality-in-data-processing.md)

## Sources

- Patrick Hayden, Richard Jozsa, Dénes Petz and Andreas Winter, Structure of states which satisfy strong subadditivity of quantum entropy with equality, Communications in Mathematical Physics 246 (2004), 359–374 — [checked edition](https://arxiv.org/abs/quant-ph/0304007), §V, equations 10–11 and the paragraph before Theorem 6.

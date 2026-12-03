# Zero conditional mutual information and exact recovery

For finite-dimensional complex ρ_ABC,I(A:C|B)_ρ=0 iffρ_ABC is a short quantum Markov
chain. On the support of ρ_AB, the Petz formula for Tr_C with referenceρ_A⊗ρ_BC acts
asid_A⊗R_B→BC. A suitable productCPTP extension of the B-map gives this factorization on
the full carrier and recoversρ_AB.

## Proof sketch

WriteI(A:C|B) as relative-entropy loss underTr_C and usePetz equality on the marginal
supports. The rawA-factor is compression bysuppρ_A, so the product formula is first
asserted only on that support. Extend the B-map to CPTP and tensor withid_A; this chosen
extension recoversρ_AB. With the existing Umegaki definition in nats, the exact loss
identity is D_nats(ρABC||ρA⊗ρBC)−D_nats(ρAB||ρA⊗ρB)=(ln 2)I_bits; the equality criterion
is therefore unaffected.

## Depends on

- [Quantum conditional mutual information](quantum-conditional-mutual-information.md)
- [Short quantum Markov chains](short-quantum-markov-chain.md)

## Proof depends on

- [Equality in quantum relative-entropy data processing](petz-equality-in-data-processing.md)

## Sources

- Patrick Hayden, Richard Jozsa, Dénes Petz and Andreas Winter, Structure of states which satisfy strong subadditivity of quantum entropy with equality, Communications in Mathematical Physics 246 (2004), 359–374 — [checked edition](https://arxiv.org/abs/quant-ph/0304007), §V, equations 10–11 and the paragraph beforeTheorem 6.

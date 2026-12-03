# Structure of quantum Markov states

A finite-dimensional complexρ_ABC hasI(A:C|B)=0 iffH_B admits a
decomposition $⊕_jH_{B_L^j}⊗H_{B_R^j}$ for which $ρ_ABC=⊕_j p_jρ_{A B_L^j}⊗ρ_{B_R^j C}$. The
states and weights are normalized on their supported blocks.

## Proof sketch

Apply exactPetz recovery and the invariant-state decomposition onB to derive the tensor
blocks. Conversely each block has zero conditional mutual information, and the classical
direct-sum weights cancel in the entropy combination.

## Depends on

- [Quantum conditional mutual information](quantum-conditional-mutual-information.md)

## Proof depends on

- [Zero conditional mutual information and exact recovery](zero-cmi-iff-exact-recovery.md)
- [Invariant-state tensor-block decomposition](koashi-imoto-state-decomposition.md)

## Sources

- Patrick Hayden, Richard Jozsa, Dénes Petz and Andreas Winter, Structure of states which satisfy strong subadditivity of quantum entropy with equality, Communications in Mathematical Physics246 (2004), 359–374 — [checked edition](https://arxiv.org/abs/quant-ph/0304007), Theorem6 and proof, author-copy pp.4–6.

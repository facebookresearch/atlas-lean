# Invariant-state tensor-block decomposition

Let ρ₁,…,ρ_K be states on a finite-dimensional complex H whose joint support is H. There is
a decomposition H=⊕_jJ_j⊗K_j with $ρ_k=⊕_j q_{j|k}ρ_{j|k}⊗ω_j$, where ω_j is independent of k,
such that every CPTP map T fixing all ρ_k restricts on B(J_j⊗K_j) as $id_{J_j}⊗T_j$
with T_j(ω_j)=ω_j. An arbitrary unitary extension off an initialized environment support
need not have global block form.

## Proof sketch

Use the finite-dimensional fixed-point operator algebra common to all state-preserving
channels and its matrix-block decomposition. The source’s Appendix proves the stated
form using ergodic projections.

## Depends on

- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Sources

- Patrick Hayden, Richard Jozsa, Dénes Petz and Andreas Winter, Structure of states which satisfy strong subadditivity of quantum entropy with equality, Communications in Mathematical Physics 246 (2004), 359–374 — [checked edition](https://arxiv.org/abs/quant-ph/0304007), Appendix, joint-support reduction before Theorem 10; state decomposition Theorem 10(1); channel formulation Proposition 11(2′), pp.7–8.

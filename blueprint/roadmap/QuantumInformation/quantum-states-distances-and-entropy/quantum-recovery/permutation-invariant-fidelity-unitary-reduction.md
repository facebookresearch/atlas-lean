# A unitary reduction for permutation-invariant fidelity

For finite-dimensional complex R,S, permutation-invariant ρ_{R^nS^n}≥0, σ_RS≥0 and a
permutation-invariant W on R^n with ||W||≤1, there is a unitary U_R
satisfying F(ρ_{R^nS^n},U_R^⊗nσ_RS^⊗n(U_R*)^⊗n)≥(n+1)^{-d²}F(Wρ_{R^nS^n}W*,σ_RS^⊗n),
where d=dim R(dim S)².

## Proof sketch

Purify permutation-invariant data, use the fixed-marginal de Finetti domination to
recover a one-copy extension, and apply Uhlmann’s theorem twice. The polynomial factor
disappears after taking nth roots in the recovery proof.

## Depends on

- [Fidelity of positive semidefinite matrices](../density-matrices-and-fidelity/root-fidelity.md)
- [Density matrices, pure states and reduced states](../density-matrices-and-fidelity/density-matrices-and-reduced-states.md)

## Expansion

- Fawzi–Renner Lemma 3.1 fixed-marginal de Finetti domination and Lemma 4.1 fidelity extension: precise source passages read, not yet separate candidate pages

## Sources

- Omar Fawzi and Renato Renner, Quantum conditional mutual information and approximate Markov chains, Communications in Mathematical Physics 340 (2015), 575–611 — [checked edition](https://doi.org/10.1007/s00220-015-2466-x), Lemma 4.2 and proof via Lemma 4.1 and Lemma 3.1, equations 88–99.

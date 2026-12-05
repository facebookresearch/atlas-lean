# Relative entropy under subexponential postselection

Let ρ be a finite-dimensional density matrix and σ≥0 with supp ρ⊆supp σ. Let W_n be CPTNI maps
on the nth tensor power and assume liminf_n e^{ξn}TrW_n(ρ^⊗n)>0 for every ξ>0. Then
limsup_n n^{-1}D_N(W_n(ρ^⊗n)||W_n(σ^⊗n))≤D(ρ||σ).

## Proof sketch

Use the source’s exponentially accurate operator-dominated approximants to ρ^⊗n, apply W_n
to their order inequality, and normalize by the subexponential success probability. The
operator-domination relative-entropy bound yields the limit.

## Depends on

- [Relative entropy with a nonnormalized positive reference](normalized-positive-relative-entropy.md)
- [Quantum channel](../../quantum-operations/quantum-channel.md)

## Expansion

- Fawzi–Renner Lemmas 2.1–2.2: asymptotic operator domination, not yet separate candidate pages

## Sources

- Omar Fawzi and Renato Renner, Quantum conditional mutual information and approximate Markov chains, Communications in Mathematical Physics 340 (2015), 575–611 — [checked edition](https://doi.org/10.1007/s00220-015-2466-x), Lemma 2.3 and its proof via Lemmas 2.1–2.2, equations 32–40.

# Cumulants of consecutive products

Partition a₁,…,a_n into nonempty consecutive blocks and let A_j be the product in block
j, j=1,…,m. If ρ is that interval partition and τ∈NC(m), then
κ_τ(A₁,…,A_m)=Σ_{π∈NC(n),π∨ρ=τ̂}κ_π(a₁,…,a_n), where τ̂ is the partition lifted across
the interval blocks. In particular the one-block cumulant uses the condition π∨ρ=1_n.

## Proof sketch

Sum both sides over refinements and use the moment-cumulant recurrence; Möbius inversion
gives the formula. Consecutive-block merging is AGZ5.3.18, and iteration gives the
displayed interval-partition form.

## Depends on

- [Multivariate free cumulants](multivariate-free-cumulants.md)

## Sources

- Anderson, Guionnet and Zeitouni, An Introduction to Random Matrices, 2010 — [checked edition](https://www.math.nyu.edu/~zeitouni/cupbook.pdf), Lemma 5.3.18 and proof, equation 5.3.11.
- Roland Speicher, Free Probability Theory, lecture notes 2018–2019, presenting established free-product theory — [checked edition](https://arxiv.org/abs/1908.08125), Theorem 3.20 and proof.

# Grothendieck bound for XOR-game advantage

For a finite two-player XOR game G, let tau(G) be its winning probability under
uniformly random independent answers. Then $\omega_q(G)-\tau(G)\le
K_G^R[\omega_c(G)-\tau(G)]$, where omega_c is the classical value and omega_q is the
finite-dimensional entangled value. For a game accepting exactly one XOR bit for each
question pair, tau(G)=1/2.

## Proof sketch

Form the real matrix of question probabilities times the difference of the two XOR
acceptance values. Classical advantage is its sign supremum; Tsirelson correspondence
makes quantum advantage its unit-vector supremum. Apply the real Grothendieck
inequality, treating zero classical advantage by continuity or the zero matrix case.

## Depends on

- [The real Grothendieck constant](../../../Analysis/banach-spaces/geometry-of-banach-spaces/grothendieck-inequalities/real-grothendieck-constant.md)
- [Two-player nonlocal games: classical and entangled values](../two-player-nonlocal-games-classical-and-entangled-values.md)

## Proof depends on

- [Bipartite observable correlations as real unit vectors](../pauli-groups-and-clifford-observables/observable-to-vector-correlations.md)
- [Tsirelson's vector-to-observable realization](../pauli-groups-and-clifford-observables/tsirelson-vector-realization.md)
- [Grothendieck's inequality (real case)](../../../Analysis/banach-spaces/geometry-of-banach-spaces/grothendieck-inequality-real.md)

## Sources

- Richard Cleve, Peter Høyer, Benjamin Toner and John Watrous, Consequences and limits of nonlocal strategies, Proceedings of CCC 2004, 236–249; revised author version arXiv:quant-ph/0404076v2 — [checked edition](https://arxiv.org/pdf/quant-ph/0404076v2), §5.3, Proposition 5, Definition 6 and Theorem 7 with proof, author pp. 15–17.

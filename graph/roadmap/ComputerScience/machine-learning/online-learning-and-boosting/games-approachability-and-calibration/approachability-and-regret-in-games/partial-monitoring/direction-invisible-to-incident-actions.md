# A loss-separating direction invisible to incident actions

In a finite partial-monitoring game, let $a,b$ be neighbours that are not locally observable. No global observability is assumed. There is a vector $q\in\mathbb R^d$ satisfying

$$
\sum_{i=1}^d q_i=0,\qquad
S_cq=0\quad(c\in N_{ab}),\qquad
\langle\ell_a-\ell_b,q\rangle=1.
$$

The signal constraint includes every action whose cell contains $C_a\cap C_b$, not only the two endpoints.

## Depends on

- [Minimax regret in a finite partial-monitoring game](partial-monitoring-minimax-regret.md)
- [Cells and neighbours in partial monitoring](partial-monitoring-cells-and-neighbours.md)
- [Signal matrices and observability in partial monitoring](partial-monitoring-observability.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../../../../../../Analysis/hilbert-spaces/of-complete-space.md)

## Sources

- T. Lattimore and C. Szepesvári, [*Bandit Algorithms*][lattimore2020banditonline], Cambridge University Press (2020), authors’ free online edition (PDF dated 12 August 2024), §37.4, proof of Theorem 37.12, Step 1, pp. 489–490 (the vector $q$ before equation (37.7)); §37.9, Note 3, pp. 503–504 (orthogonal decomposition).
- T. Lattimore and C. Szepesvári, [*Cleaning up the neighborhood: A full classification for adversarial partial monitoring*][lattimore2019cleaning], ALT 2019, PMLR 98, Appendix C, proof of Theorem 13, Step 1, PDF pp. 20–21 (the stacked matrix and the normalized direction).

[lattimore2019cleaning]: https://proceedings.mlr.press/v98/lattimore19a/lattimore19a.pdf
[lattimore2020banditonline]: https://tor-lattimore.com/downloads/book/book.pdf

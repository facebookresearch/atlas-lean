# The Flipper game characterizes monadically stable graph classes

Monadically stable graph classes have a game characterization in which deleting a vertex, the move of the Splitter game for nowhere dense classes, is replaced by complementing adjacency between two vertex sets.

An *atomic flip* is given by a pair $(A, B)$ of possibly intersecting vertex sets; applying it to a graph $G$ yields the graph $G \oplus F$ on $V(G)$ in which, for distinct $u, v$, adjacency is inverted when $(u, v) \in (A \times B) \cup (B \times A)$ and kept otherwise. In the *Flipper game of radius $r$* on $G$, set $G_0 = G$; in round $i \ge 1$, if $G_{i-1}$ has one vertex then Flipper wins; otherwise Localizer chooses a vertex $v$ and the game moves to the subgraph of $G_{i-1}$ induced by the ball of radius $r$ around $v$ in $G_{i-1}$, and Flipper then applies an atomic flip to it to produce $G_i$.

**Theorem (Gajarský, Mählmann, McCarty, Ohlmann, Pilipczuk, Przybyszewski, Siebertz, Sokołowski, Toruńczyk).** A class $\mathcal{C}$ of graphs is [monadically stable](monadically-stable-and-monadically-dependent-classes.md) if and only if for every $r \in \mathbb{N}$ there is $k \in \mathbb{N}$ such that for every $G \in \mathcal{C}$, Flipper can win the radius-$r$ Flipper game on $G$ within $k$ rounds.

**Background remarks (not part of the statement).**

- The informal description in the introduction of the source has Flipper move first in each round, flipping before Localizer restricts to a ball; the rules above, in which Localizer moves first, are the formal rules given in the source's Section 2.
- This parallels the theorem of Grohe, Kreutzer and Siebertz that a class is nowhere dense exactly when Splitter, who deletes a vertex in each round, wins the radius-$r$ Splitter game in a bounded number of rounds.
- Two proofs are given: one model-theoretic, through a separation property of monadically stable classes, and one through flip-flatness, the property that for every $r$ every large vertex set contains a still large set that becomes distance-$r$ independent after a bounded number of flips, which is known to characterize monadic stability.

## Depends on

- [Stable, dependent, monadically stable and monadically dependent classes](monadically-stable-and-monadically-dependent-classes.md)

## Proof depends on

- [Stable, dependent, monadically stable and monadically dependent classes](monadically-stable-and-monadically-dependent-classes.md)

## Expansion

Needs pages for flips and the Flipper game as definitions, for flip-flatness and its characterization of monadic stability (proved by Dreier, Mählmann, Siebertz and Toruńczyk), and for the Splitter game theorem for nowhere dense classes. The model-theoretic proof (separation in monadically stable models, confining Flipper game) is long and spans several pages.

## Sources

- J. Gajarský, N. Mählmann, R. McCarty, P. Ohlmann, M. Pilipczuk, W. Przybyszewski, S. Siebertz, M. Sokołowski and S. Toruńczyk, "Flipper games for monadically stable graph classes", ICALP 2023, LIPIcs 261, 128:1–128:16, [doi:10.4230/LIPIcs.ICALP.2023.128](https://doi.org/10.4230/LIPIcs.ICALP.2023.128), open access ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol261-icalp2023/LIPIcs.ICALP.2023.128/LIPIcs.ICALP.2023.128.pdf)): Section 1 (the informal description of the Flipper game on p. 128:4, Theorem 4, comparison with the Splitter game of Theorem 3, and the two proofs), Section 2, paragraphs "Flips" and "Flipper game" (formal rules of the game, p. 128:8) and Definition 7 (flip-flatness). The full version [arXiv:2301.13735v2](https://arxiv.org/abs/2301.13735v2) states the theorem as Theorem 1.3 and flip-flatness as Definition 1.

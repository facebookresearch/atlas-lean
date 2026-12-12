# A halting move wins the rewrite game of a Turing machine

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, halting states $F$, initial state $q_0$, tape alphabet $\Gamma$, left end marker $\natural$, blank $\beta$ and transition function $\delta$, and let $G_T$ be [its rewrite game](rewrite-game-of-a-turing-machine.md), with language $L_T$ of starting positions. The first player, A, makes the first move of a play and the second player, B, the second; after $k$ moves it is A's turn when $k$ is even. Consider a play of $G_T$ from a word $w_0 \in L_T$. If player A makes a move by a halting
rule, (10) or (11), then no rule applies to the resulting word, and A wins. After any other move of
A, player B has a move.

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)

## Proof sketch

After a halting rule the word contains no head symbol, so no rule applies. After A applies (2), (6)
or (7), B can apply (3); after A applies (4), (8) or (9), B can apply (5).

## Proof depends on

- [Head symbols along a play of the rewrite game of a Turing machine](head-symbols-along-a-play-of-the-rewrite-game.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.2, Lemma 26 and its proof.

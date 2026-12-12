# Head symbols along a play of the rewrite game of a Turing machine

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, halting states $F$, initial state $q_0$, tape alphabet $\Gamma$, left end marker $\natural$, blank $\beta$ and transition function $\delta$, and let $G_T$ be [its rewrite game](rewrite-game-of-a-turing-machine.md), with language $L_T$ of starting positions. The first player, A, makes the first move of a play and the second player, B, the second; after $k$ moves it is A's turn when $k$ is even. Let $w_0 \in L_T$, and let $w$ be a word reached from $w_0$ by $k \ge 0$ moves of
$G_T$.

- The word $w$ contains exactly one letter of $Q$.
- If $k$ is even, so that it is A's turn, then $w$ contains neither $\rhd_B$ nor $\lhd_B$, and it
  contains exactly one occurrence of a letter of $\{\rhd_A, \lhd_A\}$.
- If $k$ is odd, so that it is B's turn, then $w$ contains neither $\rhd_A$ nor $\lhd_A$, and it
  contains at most one occurrence of a letter of $\{\rhd_B, \lhd_B\}$. If $w$ contains no head
  symbol, the last move applied a halting rule, (10) or (11).

Consequently B can only ever apply the rules (3) and (5), and A only the other rules: (2), (4) and
(6) to (11).

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)

## Proof sketch

The source states that easy inductions on $k$ show the three items, and that the consequence follows
at once.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.2, Lemma 25 and the paragraph after it.

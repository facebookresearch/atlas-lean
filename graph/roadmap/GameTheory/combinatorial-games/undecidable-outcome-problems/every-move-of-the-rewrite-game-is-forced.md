# Every move of the rewrite game of a Turing machine is forced

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, halting states $F$, initial state $q_0$, tape alphabet $\Gamma$, left end marker $\natural$, blank $\beta$ and transition function $\delta$, and let $G_T$ be [its rewrite game](rewrite-game-of-a-turing-machine.md), with language $L_T$ of starting positions. The first player, A, makes the first move of a play and the second player, B, the second; after $k$ moves it is A's turn when $k$ is even. Let $w_0 \in L_T$. There are a unique sequence of words $w_1, \dots, w_n$ and a unique
sequence of rule applications $r_0, \dots, r_{n-1}$ of $G_T$ such that $r_i$ rewrites $w_i$ into
$w_{i+1}$ for $0 \le i < n$ and no rule applies to $w_n$: from each word reached from $w_0$ there is
at most one move, so the play from $w_0$ is forced. Moreover, $w_0$ is an [N-position](is-n.md), that is,
player A wins, if and only if $n > 0$ and $r_{n-1}$ applies a halting rule, (10) or (11).

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Is N](is-n.md)

## Proof sketch

By the lemma on head symbols, no word reached from $w_0$ has more than one head symbol. A word with
one head symbol $h$ admits at most one rule application: for $h = \lhd_B$ only (3) and for
$h = \rhd_B$ only (5) can apply; for $h = \lhd_A$ only one of (2), (6), (8) and (10) can apply, because
$T$ is deterministic, and similarly for $h = \rhd_A$. The lemma on halting moves then gives the
characterization of the winner.

## Proof depends on

- [Head symbols along a play of the rewrite game of a Turing machine](head-symbols-along-a-play-of-the-rewrite-game.md)
- [A halting move wins the rewrite game of a Turing machine](a-halting-move-wins-the-rewrite-game.md)
- [Is P of is Final](is-p-of-is-final.md)
- [Is P iff](is-p-iff.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.2, Proposition 27 and its proof.

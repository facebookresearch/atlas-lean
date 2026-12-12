# An explicit winning start for a machine that halts

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, halting states $F$, initial state $q_0$, tape alphabet $\Gamma$, left end marker $\natural$, blank $\beta$ and transition function $\delta$, and let $G_T$ be [its rewrite game](rewrite-game-of-a-turing-machine.md), with language $L_T$ of starting positions. If $T$ halts on the empty word after $m \ge 1$ transitions, then the word

$$w = \natural\lhd_A q_0\big(\#^{2^{m+1}}\beta\big)^m$$

of $L_T$ is an [N-position](is-n.md) of $G_T$, a win for the first player.

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Is N](is-n.md)

## Proof sketch

The source derives it by an induction from the lemma on one transition in $2n$ moves: a transition
that moves the head to the right, or to the left, is simulated completely when $4n$ symbols $\#$
follow, or precede, the factor holding the head. The last of the $m$ transitions enters a halting
state, so the play ends with a halting rule, which wins.

## Proof depends on

- [One transition of the machine in 2n moves of its rewrite game](one-transition-in-2n-moves-of-the-rewrite-game.md)
- [Every move of the rewrite game of a Turing machine is forced](every-move-of-the-rewrite-game-is-forced.md)

## Remarks

The source's claims beyond the statement above. "Let us assume that $T$ halts on the empty word after $m$ transitions.
Then, the following word $w$ is a winning position for $G$." (Section 5.4, Proposition 32.) No settling source backs
the case $m = 0$, in which the initial state $q_0$ is a halting state.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.4, Proposition 32 and the paragraph before it.

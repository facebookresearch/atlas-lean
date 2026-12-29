# A Turing machine with a non-halting initial state that halts on the empty word has a winning starting position

Let $T = (Q, q_0, q_{\mathrm{acc}}, q_{\mathrm{rej}}, \Gamma, \natural, \beta, \delta)$ be a [deterministic Turing machine with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with halting states $F = \{q_{\mathrm{acc}}, q_{\mathrm{rej}}\}$, [rewrite game](rewrite-game-of-a-turing-machine.md) $G_T$ and starting language $L_T$, whose initial state $q_0$ is not in $F$. If $T$ [halts on the empty word](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md), the language $L_T$ contains an [N-position](is-n.md) of $G_T$, a position from which the first player wins.

## Remarks

The source's claims beyond the statement above. A non-halting transition of $T$ is carried out completely in $2n$ moves of $G_T$, leaving the head symbol next to the tape symbol that $T$ scans next, when, for some $n \ge 1$, the factor made of the state, the head symbol and the scanned tape symbol is followed, for a move to the right, or preceded, for a move to the left, by $4n$ padding symbols $\#$ and then a tape symbol (Lemma 31, §5.4, p. 18). If $T$ halts on the empty word in $m \ge 1$ transitions, the word $\natural\,{\lhd_A}\,q_0\,\bigl(\#^{2^{m+1}}\beta\bigr)^m$ of $L_T$ is an N-position of $G_T$ (Proposition 32, §5.4, p. 18, quoted here for $m \ge 1$).

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Is N](is-n.md)
- [Halting on the empty word](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md)

## Proof depends on

- [Play from a starting position of the game of a Turing machine is forced](play-from-a-starting-position-is-forced.md)

## Expansion

A good expansion adds a page for Lemma 31 of the source, on the moves of $G_T$ that carry out one non-halting transition of $T$, and a page for its Proposition 32 with $m \ge 1$, on an N-position in $L_T$ for a machine that halts in $m$ transitions, and lists them under Proof depends on.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.4, Lemma 31 with its proof, Proposition 32 and Corollary 33, p. 18 (the case $q_0 \notin F$).

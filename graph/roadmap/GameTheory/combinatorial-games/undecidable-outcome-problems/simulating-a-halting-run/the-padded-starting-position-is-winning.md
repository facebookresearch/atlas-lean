# The padded starting position of a machine that halts on the empty word is winning

Let $T = (Q, q_0, q_{\mathrm{acc}}, q_{\mathrm{rej}}, \Gamma, \natural, \beta, \delta)$ be a [deterministic Turing machine with a left end marker](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with [rewrite game](../rewrite-game-of-a-turing-machine.md) $G_T$ and starting language $L_T$, and let $m \ge 1$. If $T$ [halts on the empty word](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md) in $m$ transitions, then the word

$$
w_m = \natural\,{\lhd_A}\,q_0\,\bigl(\#^{2^{m+1}}\,\beta\bigr)^m
$$

of $L_T$ is an [N-position](../is-n.md) of $G_T$, a position from which the first player wins.

## Depends on

- [Deterministic Turing machines with a left end marker](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [Halting on the empty word](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md)
- [The rewrite game of a Turing machine](../rewrite-game-of-a-turing-machine.md)
- [Is N](../is-n.md)

## Proof depends on

- [Moves of the rewrite game carry out a non-halting transition of the machine](moves-carry-out-a-non-halting-transition.md)
- [Play from a starting position of the game of a Turing machine is forced](../play-from-a-starting-position-is-forced.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.4, the paragraph after Lemma 31 and Proposition 32, p. 18 (the case $m \ge 1$).

# A Turing machine with a non-halting initial state that halts on the empty word has a winning starting position

Let $T = (Q, q_0, q_{\mathrm{acc}}, q_{\mathrm{rej}}, \Gamma, \natural, \beta, \delta)$ be a [deterministic Turing machine with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with halting states $F = \{q_{\mathrm{acc}}, q_{\mathrm{rej}}\}$, [rewrite game](rewrite-game-of-a-turing-machine.md) $G_T$ and starting language $L_T$, whose initial state $q_0$ is not in $F$. If $T$ [halts on the empty word](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md), the language $L_T$ contains an [N-position](is-n.md) of $G_T$, a position from which the first player wins.

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Is N](is-n.md)
- [Halting on the empty word](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md)

## Proof depends on

- [The padded starting position of a machine that halts on the empty word is winning](simulating-a-halting-run/the-padded-starting-position-is-winning.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.4, Corollary 33, p. 18 (the case $q_0 \notin F$).

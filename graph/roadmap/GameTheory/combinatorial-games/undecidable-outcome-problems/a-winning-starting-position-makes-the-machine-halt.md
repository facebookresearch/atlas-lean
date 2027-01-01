# A winning starting position of the game of a Turing machine makes the machine halt

Let $T$ be a [deterministic Turing machine with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with [rewrite game](rewrite-game-of-a-turing-machine.md) $G_T$ and starting language $L_T$. If some word $w_0 \in L_T$ is an [N-position](is-n.md) of $G_T$, a position from which the first player wins, then $T$ [halts on the empty word](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md).

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Is N](is-n.md)
- [Halting on the empty word](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md)

## Proof depends on

- [Play from a starting position of the game of a Turing machine is forced](play-from-a-starting-position-is-forced.md)
- [Positions of the game of a Turing machine follow the run of the machine](positions-follow-the-run-of-the-machine.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.3, Corollary 30 and its proof, p. 17.

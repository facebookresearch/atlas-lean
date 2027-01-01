# Positions of the game of a Turing machine follow the run of the machine

Let $T = (Q, q_0, q_{\mathrm{acc}}, q_{\mathrm{rej}}, \Gamma, \natural, \beta, \delta)$ be a [deterministic Turing machine with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with [rewrite game](rewrite-game-of-a-turing-machine.md) $G_T$ and starting language $L_T$. Let $D$ be the language $\Gamma^*\bigl(Q\,{\rhd_A}\,\Gamma + \Gamma\,{\lhd_A}\,Q\bigr)\Gamma^*$. For a word $u = u_0 u_1 \cdots u_k$ of $D$, let $\mathrm{State}(u)$ be its letter in $Q$, let $\mathrm{Tape}(u)$ be the infinite sequence $v\beta^\omega$, where $v \in \Gamma^*$ is obtained from $u$ by deleting its letters in $Q \cup \{\rhd_A, \lhd_A\}$, and let $\mathrm{Head}(u) = j - 1$, where $u_j$ is the letter of $u$ in $\{\rhd_A, \lhd_A\}$. For a word $w$, let $\varphi(w)$ be the word $w$ with every padding symbol $\#$ deleted.

Let $w_0 \in L_T$, and let $w_0, w_1, \dots, w_n$ be the [play from $w_0$](play-from-a-starting-position-is-forced.md), in which each move is forced. For every even $i$ with $0 \le i < n$ such that $\varphi(w_i)$ lies in $D$, the [run of $T$ on the empty word](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md) reaches a configuration with state $\mathrm{State}(\varphi(w_i))$, tape $\mathrm{Tape}(\varphi(w_i))$ and head position $\mathrm{Head}(\varphi(w_i))$.

## Remarks

The source's claims beyond the statement above. In a word $u$ of $D$, the letter of $\mathrm{Tape}(u)$ at index $\mathrm{Head}(u)$ is the tape symbol next to the head symbol, on its left for $\lhd_A$ and on its right for $\rhd_A$ (§5.3, the remark after Definition 28, p. 17).

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Play from a starting position of the game of a Turing machine is forced](play-from-a-starting-position-is-forced.md)
- [Halting on the empty word](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/halting-on-the-empty-word.md)

## Proof depends on

None.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.3, Definition 28 with the remark after it, and Proposition 29 with its proof, p. 17 (on the domain of Definition 28), stated there for the positions at which the first player is to move, the even $i$.

# The rewrite game of a Turing machine

Let $T = (Q, q_0, q_{\mathrm{acc}}, q_{\mathrm{rej}}, \Gamma, \natural, \beta, \delta)$ be a [deterministic Turing machine with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with halting states $F = \{q_{\mathrm{acc}}, q_{\mathrm{rej}}\}$. Its *rewrite game* $G_T$ is the [rewrite game](rewrite-games.md) over the alphabet

$$
A_T = Q \uplus \Gamma \uplus \{\#\} \uplus \{\rhd_A, \rhd_B, \lhd_A, \lhd_B\},
$$

the disjoint union of the states, the tape symbols, a padding symbol $\#$ and four *head symbols*, whose subscript names a player, $A$ for the first player and $B$ for the second. The rules of $G_T$ are the following.

- *Shift rules*, for every state $q \in Q$:

    $$
    \#\#\#\#\,{\lhd_A}\,q \to \#\,{\lhd_B}\,q\,\#\#, \qquad \#\,{\lhd_B}\,q \to {\lhd_A}\,q, \qquad q\,{\rhd_A}\,\#\#\#\# \to \#\#\,q\,{\rhd_B}\,\#, \qquad q\,{\rhd_B}\,\# \to q\,{\rhd_A}.
    $$

- *Transition rules*, for all states $p, q \in Q \setminus F$ and tape symbols $\alpha, \gamma \in \Gamma$: if $\delta(p, \alpha) = (q, \gamma, \lhd)$,

    $$
    \#\#\#\#\,\alpha\,{\lhd_A}\,p \to \#\,{\lhd_B}\,q\,\#\#\,\gamma, \qquad \#\#\#\#\,p\,{\rhd_A}\,\alpha \to \#\,{\lhd_B}\,q\,\#\#\,\gamma,
    $$

    and if $\delta(p, \alpha) = (q, \gamma, \rhd)$,

    $$
    \alpha\,{\lhd_A}\,p\,\#\#\#\# \to \gamma\,\#\#\,q\,{\rhd_B}\,\#, \qquad p\,{\rhd_A}\,\alpha\,\#\#\#\# \to \gamma\,\#\#\,q\,{\rhd_B}\,\#.
    $$

- *Halting rules*, for every state $p \in Q \setminus F$ and tape symbol $c \in \Gamma$ such that $\delta(p, c) = (q, d, x)$ for some $q \in F$, $d \in \Gamma$ and $x \in \{\lhd, \rhd\}$:

    $$
    c\,{\lhd_A}\,p \to q, \qquad p\,{\rhd_A}\,c \to q.
    $$

The right-hand side of each rule is shorter than its left-hand side, so the rules define a rewrite game, as on [Of Length Decreasing](of-length-decreasing.md). The *starting language* of $T$ is the language

$$
L_T = \natural\,{\lhd_A}\,q_0\,(\# + \beta)^*
$$

over $A_T$: the words $\natural\,{\lhd_A}\,q_0\,u$ with $u$ a word over the letters $\#$ and $\beta$.

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [Rewrite games](rewrite-games.md)
- [Of Length Decreasing](of-length-decreasing.md)

## Proof depends on

None.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.1, the alphabet (1) and the reductions (2) to (11), p. 15, and the language (12), p. 16. The source writes a dollar sign for the left end marker $\natural$, calls the players $A$ and $B$, calls the shift rules left-shift and right-shift reductions, and calls the transition rules with $\lhd$ right-transition reductions and those with $\rhd$ left-transition reductions.

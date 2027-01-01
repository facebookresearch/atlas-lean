# Moves of the rewrite game carry out a non-halting transition of the machine

Let $T = (Q, q_0, q_{\mathrm{acc}}, q_{\mathrm{rej}}, \Gamma, \natural, \beta, \delta)$ be a [deterministic Turing machine with a left end marker](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with halting states $F = \{q_{\mathrm{acc}}, q_{\mathrm{rej}}\}$ and [rewrite game](../rewrite-game-of-a-turing-machine.md) $G_T$. Say that a word $u$ over the alphabet of $G_T$ *reduces in $k$ moves* to a word $v$ if there are words $u = u_0, u_1, \dots, u_k = v$ such that each $u_{i+1}$ is obtained from $u_i$ by one application of a rule of $G_T$, as in [Rewrite games](../rewrite-games.md). Let $p, q \in Q \setminus F$ be non-halting states, $\alpha, \gamma, \theta \in \Gamma$ tape symbols and $n \ge 1$ an integer.

- If $\delta(p, \alpha) = (q, \gamma, \rhd)$, then each of the words $\alpha\,{\lhd_A}\,p\,\#^{4n}\,\theta$ and $p\,{\rhd_A}\,\alpha\,\#^{4n}\,\theta$ reduces in $2n$ moves to $\gamma\,\#^{2n}\,q\,{\rhd_A}\,\theta$.
- If $\delta(p, \alpha) = (q, \gamma, \lhd)$, then each of the words $\theta\,\#^{4n}\,\alpha\,{\lhd_A}\,p$ and $\theta\,\#^{4n}\,p\,{\rhd_A}\,\alpha$ reduces in $2n$ moves to $\theta\,{\lhd_A}\,q\,\#^{2n}\,\gamma$.

## Depends on

- [Deterministic Turing machines with a left end marker](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](../rewrite-game-of-a-turing-machine.md)
- [Rewrite games](../rewrite-games.md)

## Proof depends on

None.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.4, Lemma 31 with its proof, p. 18 (for non-halting states $p$ and $q$, the transitions the paragraph before the lemma describes).

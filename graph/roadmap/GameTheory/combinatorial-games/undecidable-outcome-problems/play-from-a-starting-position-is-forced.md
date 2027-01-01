# Play from a starting position of the game of a Turing machine is forced

Let $T$ be a [deterministic Turing machine with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md), with states $Q$, [rewrite game](rewrite-game-of-a-turing-machine.md) $G_T$ and starting language $L_T$, and let $w_0 \in L_T$. Then there are a unique $n \in \mathbb N$ and unique words $w_1, \dots, w_n$ over the alphabet of $G_T$ such that, for every $i < n$, exactly one application of a rule of $G_T$ to $w_i$ is possible, by a rule $r_i$ at one occurrence of its left-hand side, and it yields $w_{i+1}$, while no rule applies to $w_n$, a [final position](is-final.md). Moreover, $w_0$ is an [N-position](is-n.md) of $G_T$, a position from which the first player wins, if and only if $n > 0$ and $r_{n-1}$ is a halting rule.

Each word $w_i$ with $i \le n$ contains exactly one letter of $Q$. If $i$ is even, $w_i$ contains exactly one letter of $\{\rhd_A, \lhd_A\}$ and no letter of $\{\rhd_B, \lhd_B\}$; if $i$ is odd, it contains no letter of $\{\rhd_A, \lhd_A\}$ and at most one letter of $\{\rhd_B, \lhd_B\}$. For every even $i < n$, if $r_i$ is a halting rule then $i + 1 = n$, and otherwise $i + 1 < n$.

## Remarks

The source's claims beyond the statement above. A position without head symbols comes right after a halting rule (Lemma 25, §5.2, p. 16). The second player only ever applies the two shift rules $\#\,{\lhd_B}\,q \to {\lhd_A}\,q$ and $q\,{\rhd_B}\,\# \to q\,{\rhd_A}$, and the first player the other rules (§5.2, the paragraph after Lemma 25, p. 16).

## Depends on

- [Deterministic Turing machines with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Rewrite games](rewrite-games.md)
- [Is Final](is-final.md)
- [Is N](is-n.md)

## Proof depends on

- [The rewrite game of a Turing machine is strongly terminating and its starting language is star-free](rewrite-game-of-a-turing-machine-is-strongly-terminating.md)
- [Is P iff](is-p-iff.md)
- [Is P of is Final](is-p-of-is-final.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5; read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>, the published version, whose page numbers are used: §5.2, Lemmas 25 and 26, stated there for the positions at which the first player (even $i$) or the second player (odd $i$) is to move, the paragraph after Lemma 25, and Proposition 27 with its proof, p. 16.

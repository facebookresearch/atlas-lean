# A machine that halts has a winning start

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, halting states $F$, initial state $q_0$, tape alphabet $\Gamma$, left end marker $\natural$, blank $\beta$ and transition function $\delta$, and let $G_T$ be [its rewrite game](rewrite-game-of-a-turing-machine.md), with language $L_T$ of starting positions. If the initial state $q_0$ is not a halting state and $T$ halts on the empty word, then $L_T$
contains an [N-position](is-n.md) of $G_T$, a win for the first player.

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Is N](is-n.md)

## Proof sketch

The machine halts after some $m \ge 1$ transitions, and the explicit word of the proposition on a
winning start lies in $L_T$.

## Proof depends on

- [An explicit winning start for a machine that halts](an-explicit-winning-start-for-a-halting-machine.md)

## Remarks

The source's claims beyond the statement above. "If $T$ halts on the empty word, then $L$ contains a winning position
for $G$." (Section 5.4, Corollary 33.) No settling source backs the case in which $q_0$ is a halting state.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.4, Corollary 33.

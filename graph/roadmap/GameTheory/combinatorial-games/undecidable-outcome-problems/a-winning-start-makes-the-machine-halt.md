# A winning start makes the machine halt

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, halting states $F$, initial state $q_0$, tape alphabet $\Gamma$, left end marker $\natural$, blank $\beta$ and transition function $\delta$, and let $G_T$ be [its rewrite game](rewrite-game-of-a-turing-machine.md), with language $L_T$ of starting positions. If some word $w_0 \in L_T$ is an [N-position](is-n.md) of $G_T$, that is, a win for the first
player, then $T$ halts on the empty word.

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Is N](is-n.md)

## Proof sketch

Let $w_0, \dots, w_n$ be the forced play from $w_0$. Since the first player wins, $n$ is odd and the
last move applies a halting rule to a factor $\alpha\lhd_A p$ or $p\rhd_A\alpha$ of $w_{n-1}$, so
$\delta(p, \alpha)$ is defined and its state is in $F$. As $n - 1$ is even, the run of $T$ on the
empty word reaches state $p$ with the head on $\alpha$, and its next transition enters $F$.

## Proof depends on

- [Every move of the rewrite game of a Turing machine is forced](every-move-of-the-rewrite-game-is-forced.md)
- [The rewrite game of a Turing machine follows the run of the machine](the-rewrite-game-follows-the-run-of-the-machine.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.3, Corollary 30 and its proof.

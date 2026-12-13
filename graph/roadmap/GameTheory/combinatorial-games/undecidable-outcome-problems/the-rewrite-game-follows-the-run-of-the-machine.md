# The rewrite game of a Turing machine follows the run of the machine

Let $T$ be a [deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md), with states $Q$, halting states $F$, initial state $q_0$, tape alphabet $\Gamma$, left end marker $\natural$, blank $\beta$ and transition function $\delta$, and let $G_T$ be [its rewrite game](rewrite-game-of-a-turing-machine.md), with language $L_T$ of starting positions. The first player, A, makes the first move of a play and the second player, B, the second; after $k$ moves it is A's turn when $k$ is even. Let $w_0 \in L_T$, let $w_0, w_1, \dots, w_n$ be the words of a play of $G_T$ from $w_0$
that ends at a word to which no rule applies, and let $\varphi$ be the word morphism that erases the
symbol $\#$. Then for every even integer $i$ with $0 \le i < n$, the run of $T$ on the empty word
reaches, after finitely many transitions, the state $\mathrm{State}(\varphi(w_i))$ with tape
$\mathrm{Tape}(\varphi(w_i))$ and head on cell $\mathrm{Head}(\varphi(w_i))$, in the sense of
[the configuration encoded by a position](configuration-encoded-by-a-position.md).

## Depends on

- [Deterministic Turing machine with a left end marker](turing-machine-with-a-left-end-marker.md)
- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Machine configuration encoded by a position of the rewrite game](configuration-encoded-by-a-position.md)

## Proof sketch

By induction on the even integer $i$. For $i = 0$ the configuration is the initial one: state $q_0$,
tape $\natural\beta\beta\cdots$ and head $0$. For the step from $i$ to $i + 2$: if A applies (2) or (4),
B answers with (3) or (5) and $\varphi(w_{i+2}) = \varphi(w_i)$. A does not apply a halting rule,
since B could not answer. Otherwise A applies one of (6) to (9), B answers with the forced shift
rule, and $\varphi(w_{i+2})$ encodes the configuration that one transition of $T$ yields from the
one $\varphi(w_i)$ encodes; for instance (8) rewrites $u\,\alpha\lhd_A p\#\#\#\#\,v$ into
$u\,\gamma\#\#q\rhd_A\,v$, for $\delta(p, \alpha) = (q, \gamma, \rhd)$.

## Proof depends on

- [Head symbols along a play of the rewrite game of a Turing machine](head-symbols-along-a-play-of-the-rewrite-game.md)
- [A halting move wins the rewrite game of a Turing machine](a-halting-move-wins-the-rewrite-game.md)
- [Every move of the rewrite game of a Turing machine is forced](every-move-of-the-rewrite-game-is-forced.md)

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, "Taking-and-merging games as rewrite games", *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, doi:10.23638/DMTCS-22-4-5 (checked with Crossref); read as arXiv:1902.07011v4, <https://arxiv.org/abs/1902.07011v4>: Section 5.3, Proposition 29 and its proof.

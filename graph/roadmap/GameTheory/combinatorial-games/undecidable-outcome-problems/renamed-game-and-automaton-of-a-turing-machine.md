# The renamed game and automaton of a Turing machine are computable

Let $T$ be a [deterministic Turing machine with a left end marker](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-for-single-tape-turing-machines/turing-machines-with-a-left-end-marker.md) whose states and tape symbols are natural numbers, with [rewrite game](rewrite-game-of-a-turing-machine.md) $G_T$ and starting language $L_T$ over $A_T$. Let $\varphi_T\colon A_T\to\mathbb N$ send a state $q$ to $3q$, a tape symbol $\gamma$ to $3\gamma+1$, and $\#$, $\rhd_A$, $\rhd_B$, $\lhd_A$, $\lhd_B$ to $2,5,8,11,14$. Let $\mathcal A_T$ be the deterministic automaton over $\varphi_T(A_T)$ with the states $0,1,2,3$ and a rejecting sink, initial state $0$ and accepting state $3$, that moves from $0$ to $1$ on $\varphi_T(\natural)$, from $1$ to $2$ on $\varphi_T(\lhd_A)$, from $2$ to $3$ on $\varphi_T(q_0)$, from $3$ to $3$ on $\varphi_T(\#)$ and on $\varphi_T(\beta)$, and to the sink otherwise.

1. $\varphi_T$ is injective, so it is a bijection onto its image $\varphi_T(A_T)$, and $\mathcal A_T$ accepts $\varphi_T(L_T)$.
2. Let machines and pairs of a game and an automaton be encoded by finite lists of natural numbers, with primitive recursive encodings and primitive recursive decodings that also decide whether a number is the code of a valid machine. Let $f$ send the code of a machine $T$ to the code of the pair $(\varphi_T(G_T),\mathcal A_T)$, and every other number to the code of the fixed pair $(G_0,\mathcal A_0)$ of the game over the alphabet $\{0\}$ without rules and the automaton over $\{0\}$ with a single state, which is not accepting. Then $f$ is primitive recursive, hence computable, and $(G_0,\mathcal A_0)$ is in neither of the sets $W$ and $W_{\mathrm{sf}}$ of the page on [winning starting positions](winning-starting-positions-reduce-to-winning-positions.md), as $L(\mathcal A_0)$ is empty.

Here $\varphi_T(G_T)$ is the game with the alphabet renamed, as on [Renaming the alphabet of a rewrite game](renaming-the-alphabet-of-a-rewrite-game.md).

## Depends on

- [The rewrite game of a Turing machine](rewrite-game-of-a-turing-machine.md)
- [Renaming the alphabet of a rewrite game](renaming-the-alphabet-of-a-rewrite-game.md)
- [Regular languages](../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/regular-languages.md)

## Proof depends on

- A primitive recursive function is computable (`Primrec.to_comp` in Mathlib)

## Expansion

- Source check: compare the instance with the one of the source below, in which the letters are not renamed.

## Sources

- E. Duchêne, V. Marsault, A. Parreau and M. Rigo, *Taking-and-merging games as rewrite games*, *Discrete Mathematics & Theoretical Computer Science* 22(4), 2020, #5, doi:10.23638/DMTCS-22-4-5, §5.1, pp. 15–16, for the game and the language, as background. The renaming, the automaton and their computability are derived here.

# Deciding the winner of a finite game with a computable winning function is undecidable

No algorithm decides, given the number of moves and a program for the winning function, whether the first player has a winning strategy in a finite game of perfect information whose moves are natural numbers.

**Theorem.** The following problem is undecidable. Input: $m \ge 1$ and a program computing a total function $W \colon \mathbb{N}^m \to \{\mathrm{A}, \mathrm{B}\}$. Question: does player A have a [winning strategy](first-wins.md) in the [game](finite-games-with-a-computable-winning-function.md) $\mathcal{G}(m, W)$? That is, no program halts on every such input with the correct answer; on other inputs it may answer anything or run forever.

## Remarks

The source's claims beyond the statement above. Exactly one of the players has a winning strategy (Kalmár, as Poonen states in §14.1; see [exactly one wins](exactly-one-wins.md)), so the question "which player has a winning strategy?" is the same problem.

## Expansion

Given a program $p$, consider the one-move game in which A chooses a positive integer $x_1$ and wins exactly when $p$ halts within the first $x_1$ steps. This $W$ is computable from $p$, by running $p$ for $x_1$ steps, and A has a winning strategy exactly when $p$ halts. A decision procedure for the winner would therefore decide the halting problem.

Statement prerequisites:

- [Finite games with a computable winning function](finite-games-with-a-computable-winning-function.md)
- [First Wins](first-wins.md)
- [Player I wins a game](../../../SetTheory/determinacy/gale-stewart-games/iwins.md)

Proof prerequisites:

- [Halting is undecidable](../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/not-tm2-decidable-halts.md)

## Sources

- B. Poonen, "Undecidable problems: a sampler", in J. Kennedy (ed.), *Interpreting Gödel: Critical Essays*, Cambridge University Press, 2014, pp. 211–241; read as arXiv:1204.0299v2, <https://arxiv.org/abs/1204.0299v2>: Theorem 14.1 and its proof in Section 14.1. The survey states the result without attribution beyond the determinacy theorem of Kalmár.

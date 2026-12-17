# Payoff from exiting a periodic contract

A cycle has $n>0$ phases and per-phase
discount factor $b$ strictly between zero and one. Continuing through phase $j$ pays $r_j$
at that phase's start. An irreversible exit at that start instead pays $x_j$, without the
phase reward. An exit date is given by the number of complete cycles already worked and
the zero-based phase of exit in the next cycle. The continuation contract does not end
automatically after any finite number of cycles.

## Sources

- Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' 13 December 2016 edition, §6.4.1, p. 130, introduces discounted repeated rewards. The fixed-cycle participation and exit payoff is defined here.

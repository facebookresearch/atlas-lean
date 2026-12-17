# A longest legal continuation exists

Starting with just the initial state visited,
there is a legal sequence which ends without a legal next move and is at least as long as
every legal sequence. Its length plus the initial state is bounded by $2n$ for $n$ possible
board positions. In particular, play cannot go on forever even if the underlying graph cycles.

## Sources

- A. R. Karlin and Y. Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Definition 1.0.2, p. 12, and §1.2, Lemma 1.2.3, p. 21, for progressive boundedness; attainment and the moves-versus-states count are proved here.

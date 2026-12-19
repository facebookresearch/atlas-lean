# Access to every entry forces first-in, first-out behavior

Consider a finite history of ADD and successful FETCH operations from the empty Q-store. If every entry in the resulting store has its accessed flag set, the fetches followed the first-in, first-out discipline: each fetch accessed the earliest entry not previously accessed and marked the immediately preceding entry. The dummy entry at index $0$ starts accessed and does not itself have to be fetched.

## Depends on

- [Q-stores and their two operations](q-store.md)

## Proof depends on

None beyond the Q-store operations.

## Sources

- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), Section 6.1, the lemma on Q-stores with every element accessed, following the example of a non-FIFO fetch.
- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), [extended version, Appendix C.1, between Definitions 3 and 4](https://arxiv.org/pdf/1501.04511v1).

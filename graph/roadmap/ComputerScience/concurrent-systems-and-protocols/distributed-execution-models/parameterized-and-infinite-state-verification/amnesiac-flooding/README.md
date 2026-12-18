# Amnesiac flooding

A vertex decides where to forward a message without keeping a history of earlier senders. In round-delayed flooding it can keep pending destinations when a transmission is blocked. The reduction from halting uses just a triangle.

The input to the termination problem supplies a program for the delays. This differs from the eventually periodic case in §7 of Alafin, Mertzios and Spirakis, where the input also gives a round $c\ge 0$ and a period $\ell\ge 1$ such that the delay decisions at rounds $i$ and $i+\ell$ agree at every vertex and edge for all $i\ge c$.

- [Round-delayed amnesiac flooding](round-delayed-amnesiac-flooding.md)
- [Periodic infinite schedules for round-delayed flooding](periodic-infinite-schedule.md)
- [Periodic infinite schedules preclude termination](periodic-schedules-do-not-terminate.md)
- [A three-round delay pattern on the triangle](triangle-delay.md)
- [The three-round delay pattern gives a periodic infinite schedule](periodic-flooding-on-a-triangle.md)
- [Halting and termination of flooding on a triangle](halting-and-triangle-flooding.md)
- [Undecidability of termination for round-delayed amnesiac flooding](undecidability-of-flooding-termination.md)

## Sources

- Oluwatobi Alafin, George B. Mertzios and Paul G. Spirakis, [*Round-delayed amnesiac flooding*](https://mertzios.net/papers/Jour/Jour_Round-Delayed-Amnesiac-Flooding.pdf), Theoretical Computer Science 1075 (2026), article 115956, [doi:10.1016/j.tcs.2026.115956](https://doi.org/10.1016/j.tcs.2026.115956), §§3, 5 and 6, especially Lemma 6 and Theorem 5 (authors’ copy). See also Theorem 6 on the resources available per round and §7, Definition 8 and Theorem 7, on supplying the start and length of a repeating delay pattern as part of the input.
- Oluwatobi Alafin, George B. Mertzios and Paul G. Spirakis, [*Round-Delayed Amnesiac Flooding*](https://arxiv.org/abs/2604.04260v1), arXiv:2604.04260v1 (2026), §3, Definitions 1 and 2, §6, Lemma 6 and Theorems 5 and 6, and §7, Definition 8 and Theorem 7.

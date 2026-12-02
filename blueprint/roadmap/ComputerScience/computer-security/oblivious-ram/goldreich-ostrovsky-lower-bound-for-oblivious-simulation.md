# The Goldreich–Ostrovsky lower bound for oblivious simulation

Hiding which memory cell is requested costs a logarithmic factor: in the balls-and-bins model, any oblivious simulation of $t$ requests over $m$ cells by a CPU holding $b$ items makes at least $t \log_{b(b+2)} m$ probes.

**Game.** There are $m$ balls in $m$ opaque cells, ball $i$ initially in cell $i$. A player (the CPU) can hold at most $b$ balls at a time and may make random choices; it remembers for free which ball is in which cell. A request sequence $(r_1, \dots, r_t) \in [m]^t$ is fixed in advance and fully known to the player. Each action of the player sticks its hand into a cell and either takes the ball there, places a held ball there (if the cell is empty), or does nothing; an observer sees which cell is probed but not which of these happened. In round $i$ the player must end up holding ball $r_i$. Obliviousness requires that the sequence of probed cells be statistically independent of the request sequence, given its length.

**Theorem.** If the player satisfies every request sequence of length $t$ obliviously with $q$ probes, then

$$b^{q}\,(b+2)^{q} \ge m^{t}, \qquad\text{that is,}\qquad q \ge t \log_{b(b+2)} m.$$

A fixed sequence of $q$ actions satisfies at most $b^{q}$ request sequences, since after each step the player holds at most $b$ balls; a visible sequence of $q$ probed cells can be completed by at most $(b+2)^{q}$ sequences of hidden actions; and by obliviousness a single visible sequence must satisfy all $m^{t}$ request sequences. With $m = t$ this gives $\Omega(t \log t / \log b)$ probes, so for a CPU with a constant number of registers every oblivious simulation of $t$ steps of a RAM on input $y$ makes $\Omega(\max\{|y|, t \log t\})$ accesses: an average overhead of $\Omega(\log t)$ per step.

The bound holds even offline, when the whole request sequence is given before the simulation starts. It relies on statistical obliviousness and on the balls-and-bins model, in which stored items are moved between cells but never combined or encoded together.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Proof depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Expansion

- Counting lemma: a fixed action sequence of length q satisfies at most b^q request sequences.
- Counting lemma: a visible probe sequence of length q has at most (b+2)^q hidden completions.
- Independence step: statistical independence of the visible sequence from the requests forces some visible sequence in the support to satisfy all m^t request sequences.

## Sources

- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996](https://doi.org/10.1145/233551.233553): Section 6, Theorem 6 and its proof (the player–observer game, the counts $b^q$ and $(b+2)^q$, the inequality $b^q (b+2)^q > m^t$, the choice $m = t$, and the remark that the bound does not need on-line simulation); Section 1.2, Theorem C (informal statement, average $\Omega(\log t)$ overhead)

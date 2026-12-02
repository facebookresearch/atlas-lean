# The Goldreich–Ostrovsky lower bound for oblivious simulation

In the balls-and-bins model of Goldreich and Ostrovsky, hiding the memory access pattern costs at least a logarithmic factor: an oblivious simulation of $t$ steps of a RAM makes $\Omega(t \log t)$ memory accesses.

**Theorem.** In the balls-and-bins model described below, every oblivious simulation, by a probabilistic RAM, of a RAM on input $y$ makes at least $\Omega(\max\{|y|, t \log t\})$ memory accesses in order to simulate $t$ steps.

Here a RAM and its simulating probabilistic RAM are as in the definition of oblivious simulation: the CPU has a constant number of registers and the randomness is a uniformly random oracle, and obliviousness is statistical (identical distributions of access patterns). Averaged over the simulated steps, the overhead is $\Omega(\log t)$. The source states the theorem for every oblivious simulation; its proof establishes it for simulations that act as the player of the game below, storing and moving each virtual word as an indivisible ball, and that is the statement here.

The proof models the simulation as a game. There are $m$ balls in $m$ opaque cells, ball $i$ initially in cell $i$; the player (the CPU) holds at most a constant number of balls at a time, remembers for free which ball is in which cell, and may make random choices. Each action probes a cell and takes the ball there, places a held ball there, or does nothing; an observer sees the probed cell but not the action. A request sequence $(r_1, \dots, r_t) \in [m]^t$ asks that the player hold ball $r_i$ at the end of round $i$, where several rounds may end after the same action; obliviousness requires the sequence of probed cells to be statistically independent of the request sequence. Taking $m = t$ gives the theorem. Within this model the bound holds even when the whole request sequence is given to the player in advance, so it does not depend on the simulation being on-line.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Proof depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Expansion

- Counting lemma for the game: a bound on the number of request sequences in [m]^t that one sequence of probed cells can serve, valid when several rounds end after the same action. (The per-action-sequence bound used in the source's proof, at most b^q request sequences for q actions with at most b held balls, does not hold as stated when rounds may share an action.)
- Hidden completions: a visible sequence of q probes is compatible with at most (b+2)^q sequences of hidden actions.
- Independence step: statistical independence of the probed cells from the requests forces some single visible sequence to serve all m^t request sequences.
- Reduction from an oblivious simulation that stores and moves virtual words as indivisible balls to the game, and the choice m = t.

## Sources

- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996](https://doi.org/10.1145/233551.233553): Section 6, Theorem 6 (statement), its proof (the player–observer game with balls in opaque cells and actions take, place or nothing; round ends $1 \le j_1 \le \dots \le j_t = q$) and the Remark after the proof (the bound does not need on-line simulation); Section 1.2, Theorem C (informal statement; average $\Omega(\log t)$ overhead); Section 2.1.1 (constant number of CPU registers)
- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996, authors' copy — readable copy](https://web.cs.ucla.edu/~rafail/PUBLIC/09JACM.pdf)

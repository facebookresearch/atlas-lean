# The Goldreich–Ostrovsky lower bound for oblivious simulation

In the balls-and-bins model of Goldreich and Ostrovsky, a player that obliviously serves every sequence of $t$ requests to $m \ge t$ stored items must make $\Omega(t \log t)$ probes, so an oblivious simulation of arbitrary programs that stores and moves each word as an indivisible item makes $\Omega(t \log t)$ accesses to simulate $t$ steps.

**Game.** Fix integers $b \ge 1$ and $m \ge t \ge 1$. There are $m$ balls and $m$ opaque cells, each cell able to hold at most one ball; ball $i$ starts in cell $i$, and the player starts holding no ball. The player holds at most $b$ balls at a time, remembers for free which ball is in which cell, and may make random choices. Each action probes a cell and either takes the ball there (if the cell holds one and the player holds fewer than $b$ balls), places a held ball there (only if the cell is empty), or does nothing; an observer sees the probed cell but not which of these actions was taken. A request sequence $(r_1, \dots, r_t) \in [m]^t$ is fixed in advance and known to the player. A finite sequence of $q$ actions *serves* it if there are round ends $1 \le j_1 \le j_2 \le \dots \le j_t \le q$ such that the player holds ball $r_i$ just after action $j_i$, for every $i$; several rounds may end after the same action.

**Theorem.** Let $b$ be a constant. Suppose that for every request sequence in $[m]^t$ the player's play serves it with probability $1$, and that the sequence of probed cells has the same distribution for every request sequence. Then every sequence of probed cells that occurs with positive probability has length $\Omega(\max\{m, t \log t\})$, where the constant depends only on $b$.

The bound on $m$ comes from the first round: the first request may be any ball, and ball $i$ can only be obtained by probing cell $i$, so every cell is probed. Within the model the bound holds even when the whole request sequence is given to the player in advance, so it does not depend on the simulation being on-line.

**Oblivious simulation in this model.** Consequently, an oblivious simulation of arbitrary RAM programs by a probabilistic RAM whose CPU holds at most a constant number $b$ of words, and which stores and moves each virtual word as an indivisible ball, makes $\Omega(\max\{|y|, t \log t\})$ memory accesses to simulate $t$ steps of a program on input $y$: averaged over the simulated steps, the overhead is $\Omega(\log t)$. The source states its Theorem 6 for every oblivious simulation of RAMs, but its proof models the simulation by this game, and Boyle and Naor point out that the bound, including its offline case, therefore assumes a simulator that moves data items around without encoding them. The source's counting step, at most $b^q$ request sequences for each sequence of $q$ actions, fails when several rounds end after the same action; the theorem holds with the counting step repaired as in the first item of the Expansion.

## Depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Proof depends on

- [Oblivious RAM and oblivious simulation](oblivious-ram-and-oblivious-simulation.md)

## Expansion

- Repaired counting lemma: a fixed sequence of q actions serves at most C(q + t - 1, t) * b^t request sequences in [m]^t (choose the round ends 1 <= j_1 <= ... <= j_t <= q, then for each round one of the at most b balls held just after action j_i).
- Hidden completions: a sequence of q probed cells is compatible with at most (b + 2)^q sequences of hidden actions (take, nothing, or place one of at most b held balls).
- Independence step: if the probed cells have the same distribution for every request sequence and every request sequence is served with probability 1, then every probe sequence of positive probability can be completed to serve each of the m^t request sequences.
- Arithmetic: m^t <= (b + 2)^q * C(q + t - 1, t) * b^t with m >= t gives q = Omega(t log t) for constant b, for example via C(q + t - 1, t) <= 2^(q + t).
- First round: every cell is probed, so every probe sequence of positive probability has length at least m.
- Reduction from an oblivious simulation of arbitrary programs that stores and moves virtual words as indivisible balls, with a CPU holding at most b words, to the game, with m = t.

## Sources

- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996](https://doi.org/10.1145/233551.233553): Section 6, Theorem 6 (statement) and its proof: the game with $m$ non-transparent cells each capable of holding a single ball, a player holding at most $b$ balls, actions fetch the ball in a cell, place a ball in a cell that is currently empty, or nothing; round ends $1 \le j_1 \le \dots \le j_t = q$; the lower bound of $m$ from the first round; "the player should be able to handle any request sequence"; the visible sequence statistically independent of the request sequence and so able to satisfy all $m^t$ request sequences; the counting step with $b^q$; and the Remark after the proof (the bound does not need on-line simulation). Section 1.2, Theorem C (informal statement for oblivious simulation of arbitrary RAMs; average $\Omega(\log t)$ overhead); Section 2.1.1 (a constant number of CPU registers)
- [O. Goldreich and R. Ostrovsky, "Software protection and simulation on oblivious RAMs", *Journal of the ACM* 43(3):431–473, 1996, authors' copy — readable copy](https://web.cs.ucla.edu/~rafail/PUBLIC/09JACM.pdf)
- [E. Boyle and M. Naor, "Is there an oblivious RAM lower bound?", in *Proceedings of the 2016 ACM Conference on Innovations in Theoretical Computer Science (ITCS 2016)*, pp. 357–368](https://doi.org/10.1145/2840728.2840761): abstract (the Goldreich–Ostrovsky lower bound, including the offline case, assumes that the simulator behaves in a balls-and-bins fashion, shuffling data items around without encoding them)

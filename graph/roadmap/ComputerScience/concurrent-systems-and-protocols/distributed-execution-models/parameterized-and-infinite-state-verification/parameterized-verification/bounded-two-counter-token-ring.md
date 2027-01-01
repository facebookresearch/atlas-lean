# Direction-aware token rings simulate bounded two-counter machines

Let $M$ be a deterministic two-register Minsky program with a chosen start label and both counters initially zero. An instruction either increments one counter and jumps, or branches on one counter, leaving it alone on the zero branch and decrementing it on the positive branch. The other counter is unchanged. A label without an instruction halts the machine. For a nonnegative integer $b$, halting within bound $b$ means reaching such a label, possibly at the start, with both counters at most $b$ throughout the run. An increment past $b$ is an overflow, not a halt.

Let $R$ be a ring of $n\ge 3$ vertices with any designated initial vertex. Each vertex has an edge to its clockwise neighbor and one to its counterclockwise neighbor. Both ends of an edge distinguish its direction of travel. In the system $P^R$, each vertex runs a copy of the same finite-state process $P$. The initial vertex starts in the process's token-holding initial state and all others in its token-free initial state. A step transfers a single valueless token along one edge: the sender gives it up, the receiver takes it, and only these two processes change state.

**Simulation.** From $M$ one can effectively construct a single process template $P_M$, independent of $R$, with the following properties. Each token-holding state has exactly one outgoing send, each token-free state has exactly one receive per direction, and there are no other transitions. The system $P_M^R$ has a unique infinite run from its initial state.

- The initial token holder acts as controller. Each of the other $n-1$ processes stores one bit for each counter. An instruction boundary occurs exactly when the controller is in a designated subset of its token-holding states, each marked with a program label. The initial state is such a boundary. At each boundary the value of a counter is the number of its bits set to one.
- The controller selects one of six commands (increment, decrement or test for zero on either counter). Each process keeps a local command code modulo six. Between zero and five clockwise circuits advance all copies to the desired code, one step per circuit. The controller then dispatches the command counterclockwise.
- An increment succeeds exactly when the selected count is below $n-1$, and a decrement exactly when it is positive. On success the token returns clockwise and exactly one counter bit changes: a zero becomes a one for an increment, or a one becomes a zero for a decrement, in the selected counter. On failure the token returns counterclockwise and no counter bit changes. A test changes no counter bits: a clockwise return means positive and a counterclockwise return means zero.
- Reading the label and the two counts at successive boundaries gives exactly the run of $M$ through the first halt or up to and including the configuration just before the first overflow at bound $n-1$, whichever comes first. If neither occurs, the sequence is the entire infinite machine run.

The atom $\mathsf{HALT}$ holds only at the controller and there precisely at an instruction boundary with a halting label. After a halt or overflow the token keeps circulating clockwise without further instruction boundaries. Write $\mathsf{HALT}_i$ for the atom at vertex $i$. Then

$$
P_M^R \models \forall i.\,\mathbf G\neg\mathsf{HALT}_i
\quad\Longleftrightarrow\quad
M\text{ does not halt within bound }n-1.
$$

This safety formula requires the signal to be absent at every vertex at every time on every infinite run from the initial state. It holds on all such rings if and only if $M$ does not halt with unbounded counters.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Infinite run](../../../../process-calculi/labelled-transition-systems/omega-run.md)
- [The always operator of LTL](../../../../../Logic/temporal-logic/linear-temporal-logic/always.md)
- [Satisfaction of LTL formulas on runs](../../../../../Logic/temporal-logic/linear-temporal-logic/satisfies-2.md)
- [Universal path quantifier over runs](../../../../../Logic/temporal-logic/linear-temporal-logic/forall-runs.md)

## Proof depends on

None.

## Expansion

Separate the invariant for a single command from the correspondence between instruction boundaries and machine steps. In particular, the command invariant must account for clearing the pending replies after a zero result without advancing any cell's command code.

## Sources

- Benjamin Aminof, Swen Jacobs, Ayrat Khalimov and Sasha Rubin, *Parameterized Model Checking of Token-Passing Systems*, [arXiv:1311.4425v3](https://arxiv.org/abs/1311.4425v3), 2013, §§2.1–2.4, pp. 4–8 (processes, directions and indexed specifications), and §6, proof sketch for Theorem 17(1), pp. 16–17 (bit representation, command and return conventions). The exact instruction-boundary simulation and safety equivalences are derived here.

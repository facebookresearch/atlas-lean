# Synchronous $k$-set agreement with $f$ crash failures takes $\lfloor f/k \rfloor + 1$ rounds

In the synchronous message-passing model with at most $f$ crash failures, $k$-set agreement can be solved in $\lfloor f/k \rfloor + 1$ rounds, and when $n \ge f + k + 1$ no protocol halts in fewer rounds; for $k = 1$ this is the classical $f + 1$ round bound for consensus.

**Theorem (Chaudhuri, Herlihy, Lynch and Tuttle, 2000).** Consider $n$ processors that run a deterministic protocol in synchronous rounds over a completely connected network with reliable communication: in each round every processor sends messages, receives the messages sent to it in that round, and computes. At most $f$ processors fail by crashing; a processor that crashes in a round sends an arbitrary subset of the messages it is required to send in that round and sends nothing in later rounds. Let $k \ge 1$, and let each processor start with an input value from a totally ordered set $V$ containing at least $k + 1$ values. A processor that crashes in a round may send an arbitrary subset of its messages of that round but does not output in that round or later; outputs are written at the end of a round, after computing. A protocol solves *$k$-set agreement* in $r \ge 0$ rounds if, in every execution, the nonfaulty processors halt by the end of round $r$ after writing output values such that (validity) every output value is some processor's input value and (agreement) the set of output values written by the nonfaulty processors contains at most $k$ distinct values (the nonuniform version; $r = 0$ means outputs chosen without communication). Then:

- (upper bound) the protocol in which every processor repeatedly broadcasts the least value it has seen and, after $\lfloor f/k \rfloor + 1$ rounds, outputs it solves $k$-set agreement in $\lfloor f/k \rfloor + 1$ rounds;
- (lower bound) if $n \ge f + k + 1$, no protocol for $k$-set agreement tolerating $f$ crash failures halts in fewer than $\lfloor f/k \rfloor + 1$ rounds.

## Expansion

For the upper bound, call a processor a *full sender* of round $t$ if it sends all its messages of round $t$. Let $M_t$ be the set of values $v$ such that $v$ is the minimum held at time $t$ by some processor that is a full sender of round $t + 1$. Every value in $M_t$ is received in round $t + 1$ by every processor alive at the end of that round, so every processor alive at time $t + 1$ holds a minimum at most $\min M_t$, and a value $v \in M_{t+1}$ with $v < \min M_t$ can only have reached its holder through a chain of processors each of which crashed in its sending round. The counting lemma, proved by induction on $t$ with this hidden-value chain, is: if at time $t$ the minima of the processors alive at time $t$ take at least $d + 1$ distinct values, then at least $d\,t$ processors crashed by time $t$, since each of the $d$ smallest values that are not the global minimum of a full sender must have been carried by a distinct crashing processor in each of the rounds $1, \dots, t$. With $r = \lfloor f/k \rfloor + 1$ we have $k r > f$, so at most $k$ distinct values remain among the outputs of the processors alive at time $r$. The lower bound is topological: assuming a protocol that halts in $r \le \lfloor f/k \rfloor$ rounds, one builds explicitly a subdivided $k$-simplex, the "Bermuda Triangle", whose vertices are labeled by processors and their local communication graphs at time $r$; along its boundary the possible inputs change gradually through similarity chains of global states, so that the output map is a Sperner coloring. Sperner's lemma then yields a simplex whose $k + 1$ corners, realized by nonfaulty processors in a single execution, output $k + 1$ distinct values, contradicting agreement.

Key unstated prerequisites needed before this node is ready for formalization:

- A formal synchronous crash-failure model with communication graphs that record which messages are delivered in each round.
- Sperner's lemma for subdivisions of a $k$-simplex in arbitrary dimension.
- Similarity chains of global communication graphs that change one processor's input or failure behavior at a time while respecting the failure budget $f$.
- The construction of the Bermuda Triangle and the proof that the protocol's outputs form a Sperner coloring of it.

## Depends on

- [k-set agreement](../../consensus-and-agreement/k-set-agreement.md)
- [Synchronous protocol with crash failures](../../synchronous-consensus-with-crash-failures/crash-protocol.md)

## Proof depends on

- [k-set agreement](../../consensus-and-agreement/k-set-agreement.md)
- [Synchronous protocol with crash failures](../../synchronous-consensus-with-crash-failures/crash-protocol.md)
- [Finite abstract simplicial complex](../../../../Combinatorics/polytopes-simplicial-complexes/rational-homology-of-simplicial-complexes/is-simplicial-complex.md)

## Sources

- Soma Chaudhuri, Maurice Herlihy, Nancy A. Lynch and Mark R. Tuttle, "Tight bounds for $k$-set agreement", *Journal of the ACM* 47(5), 2000, 912–943, [https://doi.org/10.1145/355483.355489](https://doi.org/10.1145/355483.355489) (Section 1 for the problem and the model; Section 2, Lemmas 1 and 2 and Theorem 3 for the protocol; Theorem 24 for the lower bound under $n \ge f + k + 1$).

# Dolev–Dwork–Stockmeyer minimal synchronism for consensus

Over five binary synchrony and atomicity parameters of a message-passing system, there are exactly four minimal combinations in which consensus tolerates the failure of all processors; weakening any single favorable parameter of one of them destroys 1-resilience, or, in one case, 2-resilience.

**Theorem (Dolev, Dwork and Stockmeyer, 1987).** Consider $N \ge 2$ deterministic processors, each with an initial bit, that communicate through message buffers, and a model fixed by five parameters, each favorable or unfavorable: (1) *processors* synchronous (there is a constant $\Phi \ge 1$ such that in any time interval in which some processor takes $\Phi + 1$ steps, every nonfaulty processor takes a step) or asynchronous; (2) *communication* synchronous (there is a constant $\Delta \ge 1$ such that every message is delivered within $\Delta$ real-time steps) or asynchronous (every message is eventually delivered); (3) *message order* synchronous (messages sent to a processor are received in the real-time order in which they were sent) or asynchronous; (4) *transmission* broadcast (a processor may send to all processors in one atomic step) or point-to-point (to at most one processor per step); (5) *receive/send* atomic (receiving and sending in the same atomic step) or separate. A processor is faulty in an infinite run if it takes only finitely many steps. A protocol is *$t$-resilient for nontrivial consensus* if no reachable configuration has two decision values, each value $0$ and $1$ is the decision value of some reachable configuration, and in every infinite run with at most $t$ faulty processors in which all messages sent to nonfaulty processors are received, every nonfaulty processor decides; it solves *strong consensus* if moreover all decisions are $v$ whenever all initial bits equal $v$. Termination concerns the nonfaulty processors only: it does not require faulty processors, or all processors, to decide, and the $N$-resilient protocols below guarantee that every nonfaulty processor decides in every admissible run (if at least one processor is nonfaulty). Nontrivial consensus (both values reachable) is weaker than strong consensus (unanimous inputs force the decision), and the impossibility results are stated for the weaker requirement, the possibility results for the stronger. Then:

- In each of the following four models, with all parameters not listed unfavorable, there is an $N$-resilient strong consensus protocol: (a) synchronous processors and synchronous communication; (b) synchronous processors and synchronous message order; (c) broadcast transmission and synchronous message order; (d) synchronous communication, broadcast transmission and atomic receive/send.
- If one favorable parameter of one of these four models is made unfavorable, the resulting model has no $1$-resilient nontrivial consensus protocol, with one exception: model (d) with point-to-point transmission has a $1$-resilient strong consensus protocol but, when $N \ge 3$, no $2$-resilient nontrivial consensus protocol.

## Expansion

The positive results are explicit protocols: in model (d) each processor broadcasts its initial value and waits for $2\Delta$ silent receiving steps before deciding; in model (c) every processor decides the first value it receives; model (a) is handled by time-outs as in synchronous agreement; model (b) is proved by induction on $N$, a designated processor detecting the failure of the others from a gap of $\Phi + 1$ of its own self-addressed messages. Each impossibility result extends the bivalence argument of Fischer, Lynch and Paterson: there is a bivalent initial configuration, and every bivalent configuration can be extended so that a given processor takes a step and the configuration stays bivalent, which yields an admissible nondeciding run. Since the usual commutativity of schedules fails in these models, each case needs its own argument that some critical step can be hidden by failing one processor, or two in the point-to-point exception; impossibility in a model also gives impossibility in models with weaker transmission or receive/send parameters by a simulation, and together the results determine the maximum resiliency in all $32$ models.

Key unstated prerequisites needed before this node is ready for formalization:

- A formal run model with configurations, events, buffers that are queues or sets depending on message order, and applicability conditions encoding the constants $\Phi$ and $\Delta$.
- Definitions of $t$-admissible runs, partial correctness, nontrivial and strong consensus.
- The bivalent-initial-configuration lemma and the critical-step analysis of the Fischer–Lynch–Paterson argument.
- A simulation showing that impossibility is inherited when transmission or receive/send is weakened.

## Depends on

- [FLP impossibility of asynchronous consensus with agreement, validity and termination](../flp-impossibility.md)
- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)

## Proof depends on

- [FLP impossibility of asynchronous consensus with agreement, validity and termination](../flp-impossibility.md)
- [Asynchronous message-passing systems](../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [Bivalent state](../bivalent.md)

## Sources

- Danny Dolev, Cynthia Dwork and Larry Stockmeyer, "On the minimal synchronism needed for distributed consensus", *Journal of the ACM* 34(1), 1987, 77–97, [https://doi.org/10.1145/7531.7533](https://doi.org/10.1145/7531.7533) (Section 1 for the five parameters and the four minimal cases; Section 2 for the formal model and the definitions of resiliency and of nontrivial and strong consensus; Section 3, Theorems E1, E2, E3 and E4 for the protocols, Theorems I0, I1.1, I1.2, I2 and I3 for the impossibility results, and Theorem E1.1 for the 1-resilient protocol with point-to-point transmission; Table I for all 32 cases).

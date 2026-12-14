# Fich–Herlihy–Shavit Ω(√n) space lower bound for randomized consensus from historyless objects

Any implementation of $n$-process binary consensus from historyless objects (registers, swap and test&set registers, of any size) that satisfies nondeterministic solo termination, in particular any randomized wait-free one, uses $\Omega(\sqrt{n})$ objects.

**Theorem (Fich, Herlihy and Shavit, 1998).** An operation $f$ on an object *overwrites* an operation $f'$ if applying $f'$ and then $f$, from any value, leaves the object in the same successor state (value) as applying $f$ alone; the responses returned by the operations play no role in this definition; an operation is *trivial* if it never changes the value. An object type is *historyless* if all its nontrivial operations overwrite one another, so that its value depends only on the last nontrivial operation applied (read/write, swap and test&set registers are historyless; no bound is placed on the number of values). In $n$-process binary consensus each process performs one decide operation with input in $\{0,1\}$; in every execution all decide operations return the same value (consistency), and that value is the input of some process (validity). An implementation has *nondeterministic solo termination* if, for every reachable configuration $C$ and every process $P_i$, some finite execution from $C$ consisting only of steps of $P_i$ completes $P_i$'s operation.

For every integer $r \ge 1$ and every $n \ge 3r^2 + r$, there is no implementation of $n$-process binary consensus from $r$ historyless objects that satisfies nondeterministic solo termination. Since a randomized wait-free implementation (every process completes its operation within a finite expected number of its own steps, and no execution violates consistency or validity) has nondeterministic solo termination, every randomized wait-free implementation of $n$-process binary consensus from $r$ historyless objects satisfies

$$
3r^2 + r > n, \qquad\text{that is,}\qquad r > \frac{\sqrt{12n+1}-1}{6} = \Omega(\sqrt{n}).
$$

As consequences, randomized nonblocking implementations from historyless objects of the following objects also require $\Omega(\sqrt{n})$ base objects, for value ranges large enough that the object solves $n$-process binary consensus wait-free together with registers (the source's reductions): a compare&swap register with at least $3$ values, a bounded counter or fetch&increment register with at least $n + 1$ values, and fetch&add and fetch&decrement registers.

## Expansion

The proof works with *interruptible executions*: executions that can be broken into pieces between which other processes, poised at objects, may perform block writes. For read/write registers and identical processes the argument is short (Lemma 3.2): two solo executions with inputs $0$ and $1$ exist by solo termination, and once enough processes cover the registers each solo run writes, block writes hide one run from the other, yielding an execution that decides both $0$ and $1$. The general case builds, by induction (Lemma 3.4), an interruptible execution with *excess capacity*: enough processes poised at the relevant objects so that the execution can be hidden by overwriting; a second induction (Lemma 3.5) merges two such executions. Historylessness is exactly what makes a block of nontrivial operations reset an object regardless of its history. In Lemma 3.6 the processes are split into two sets of $(3r^2+r)/2$ processes with all inputs $0$ and all inputs $1$; the two interruptible executions they produce decide $0$ and $1$, and merging them yields an execution that decides both values.

The separation results follow by reduction: if an object type solves randomized consensus with few instances (one bounded compare&swap register by Herlihy's result; one bounded counter by Aspnes's random-walk protocol; one fetch&add register), then any implementation of that object from historyless objects inherits the $\Omega(\sqrt{n})$ bound (Theorem 2.1).

Key unstated prerequisites needed before this node is ready for formalization:

- Historyless object types: the overwrite relation on operations and the fact that a nontrivial operation erases the effect of all earlier ones
- Nondeterministic solo termination and the fact that randomized wait-free implementations satisfy it
- Interruptible executions and excess capacity, with the counting that gives the threshold $3r^2 + r$
- The reduction lemma transferring space lower bounds from consensus to objects that solve randomized consensus

## Depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Valency arguments for consensus](../../shared-memory-objects/valency-arguments-for-consensus.md)

## Proof depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Valency arguments for consensus](../../shared-memory-objects/valency-arguments-for-consensus.md)
- [Registers have consensus number one](../../shared-memory-objects/registers-have-consensus-number-one.md)

## Sources

- Faith Fich, Maurice Herlihy and Nir Shavit, "On the space complexity of randomized synchronization", *Journal of the ACM* 45(5), 1998, pp. 843–862, [https://doi.org/10.1145/290179.290183](https://doi.org/10.1145/290179.290183) (Section 2 definitions; Lemmas 3.2 and 3.6; Theorems 2.1, 3.7 and 4.4; Corollaries 4.1, 4.3 and 4.5).

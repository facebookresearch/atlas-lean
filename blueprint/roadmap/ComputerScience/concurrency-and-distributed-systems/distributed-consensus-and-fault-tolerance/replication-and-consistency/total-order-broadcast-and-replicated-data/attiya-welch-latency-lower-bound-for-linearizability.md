# Attiya–Welch latency separation between linearizability and sequential consistency

In a partition-free network with message delays in $[d - u, d]$ ($u > 0$) and unsynchronized clocks, linearizability forces both reads and writes to incur latency proportional to the delay uncertainty $u$, whereas sequential consistency allows either reads or writes to complete locally in zero time.

Consider the [timed memory-consistency system model](pacelc-tradeoff-and-latency-model.md) with reliable message delivery in $[d - u, d]$ ($d \ge u > 0$), rate-synchronized clocks with unknown offsets, and a shared read/write object $X$.

**1. Linearizability read lower bound (Theorem 3.1).** If $X$ has at least two readers and a distinct writer, every linearizable implementation of $X$ satisfies

$$
|\mathrm{Read}(X)| \ge \frac{u}{4}.
$$

**2. Linearizability write lower bound (Theorem 3.2).** If $X$ has at least two writers and a distinct reader, every linearizable implementation of $X$ satisfies

$$
|\mathrm{Write}(X)| \ge \frac{u}{2}.
$$

**3. Sequential consistency upper bounds (Theorems 3.5 and 3.6).** Given an atomic broadcast primitive with worst-case delivery bound $h$ (realizable with $h = 2d$ in this model), there exist sequentially consistent implementations of read/write objects achieving $|\mathrm{Read}| = 0$ with $|\mathrm{Write}| \le h$, and symmetrically $|\mathrm{Write}| = 0$ with $|\mathrm{Read}| \le h$.

**4. Perfect-clock, exact-delay trade-off (Section 4, Theorems 4.1–4.3).** With perfectly synchronized clocks ($C_p(t) = t$) and exact message delay $d$ ($u = 0$), every sequentially consistent implementation of at least two read/write objects satisfies $|\mathrm{Read}| + |\mathrm{Write}| \ge d$ (strengthening Lipton and Sandberg), and linearizability matches this trade-off with either $|\mathrm{Read}| = 0, |\mathrm{Write}| \le d$ or $|\mathrm{Write}| = 0, |\mathrm{Read}| \le d$.

## Proof sketch

Parts (1) and (2) use Attiya and Welch's *shifting technique* (Section 2.4, Lemmas 2.2 and 2.3): shifting a process's real-time history and clock simultaneously by $s$ preserves its local view and keeps every message delay inside $[d - u, d]$ whenever $|s| \le u/2$ around the midpoint delay $d - u/2$. For (1), assuming $|\mathrm{Read}(X)| < u/4$, an execution with all delays $d - u/2$ interleaves alternating reads by $p$ and $q$ across a write of $1$ by $r$; finding an adjacent pair returning $0$ then $1$ and shifting the second reader earlier by $u/2$ reverses their real-time order, contradicting linearizability. For (2), assuming $|\mathrm{Write}(X)| < u/2$, shifting two sequential writes by $p$ and $q$ by $-u/2$ and $+u/2$ reverses their real-time order while keeping a subsequent read's return value unchanged. For (3), local replicas updated in atomic-broadcast order allow either reads to return locally immediately while writes await self-delivery, or writes to return immediately while reads block until local pending writes are delivered.

## Depends on

- [PACELC trade-off and timed memory-consistency network model](pacelc-tradeoff-and-latency-model.md)
- [Linearizability](../../../shared-memory-concurrency/shared-memory-objects/part-01/linearizability.md)
- [Sequential consistency is weaker than linearizability and is not local](../../../shared-memory-concurrency/shared-memory-objects/shared-memory-synchronization/sequential-consistency-is-weaker-than-linearizability-and-is-not-local.md)

## Proof depends on

- [PACELC trade-off and timed memory-consistency network model](pacelc-tradeoff-and-latency-model.md)
- [Linearizability](../../../shared-memory-concurrency/shared-memory-objects/part-01/linearizability.md)
- [Sequential consistency of concurrent histories](../../../shared-memory-concurrency/shared-memory-objects/shared-memory-synchronization/sequential-consistency-of-concurrent-histories.md)

## Sources

- H. Attiya and J. L. Welch, "Sequential Consistency versus Linearizability", *ACM Transactions on Computer Systems* 12(2):91–122, 1994, [doi:10.1145/176575.176576](https://doi.org/10.1145/176575.176576), Section 2.4 (Lemmas 2.2–2.3), Section 3.1 (Theorems 3.1, 3.2, 3.5, 3.6), and Section 4.1 (Theorems 4.1–4.3).
- R. J. Lipton and J. S. Sandberg, "PRAM: A Scalable Shared Memory", Technical Report CS-TR-180-88, Princeton University, 1988, cited in Attiya and Welch (1994), Section 1.

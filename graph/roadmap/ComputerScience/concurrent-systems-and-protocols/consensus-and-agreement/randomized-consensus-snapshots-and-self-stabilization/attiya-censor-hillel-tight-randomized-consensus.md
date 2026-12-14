# Attiya–Censor: randomized consensus needs $\Theta(n^2)$ total steps against a strong adversary

In asynchronous shared memory with multi-writer multi-reader registers and a strong adversary, the total step complexity of randomized wait-free consensus, the expected total number of steps of all processes, is $\Theta(n^2)$: a layered-execution lower bound meets a new shared-coin algorithm.

**Theorem (Attiya and Censor, 2008).** Consider $n$ asynchronous processes, up to $f$ of which may fail by crashing, that communicate by reading and writing multi-writer multi-reader atomic registers and may flip local coins. Scheduling and failures are controlled by a *strong adversary*, which, before choosing each next step, observes the processes' states, including the results of all coin flips already made; a process's coin flip becomes visible to the adversary immediately after it is made, before the process's next shared-memory step. A step is one read or write of a shared register (coin flips are local and are not counted as steps). A randomized consensus algorithm must satisfy agreement and validity (every decision is the input of some process) in every execution, and every nonfaulty process must decide with probability $1$; its *total step complexity* is the expected total number of steps taken by all processes, in the worst case over adversaries. Then:

- (lower bound) there are constants $c, C > 0$ such that for all $n$ and all $f$ with $C\sqrt{n \log n} \le f \le n/2$, every $f$-tolerant randomized consensus algorithm has total step complexity at least $c f (n - f)$;
- (wait-free corollary) every wait-free randomized consensus algorithm for $n$ processes is in particular $\lfloor n/2 \rfloor$-tolerant, so applying the lower bound with the adversary restricted to crash at most $\lfloor n/2 \rfloor$ processes gives total step complexity $\Omega(n^2)$ for all sufficiently large $n$; the condition $n - f = \Omega(n)$ fails for $f = n - 1$, which is why the restriction of the adversary is needed;
- (upper bound) there is a wait-free randomized consensus algorithm with total step complexity $O(n^2)$.

## Expansion

The lower bound restricts the adversary to *layered* executions, in which each layer is a sequence of at least $n - f$ distinct processes that each take one step, the adversary choosing the next layer after seeing the processes' coin flips, and tracks the probability of each decision through notions of potence and valence that tolerate a small error probability. A configuration that is not univalent can be extended by one more layer while staying bivalent, switching or null-valent, at the cost of failing few additional processes; null-valent configurations are handled by one-round coin-flipping games analysed with an isoperimetric inequality on product probability spaces. Forcing, with high probability, $\Omega(f)$ layers, each of at least $n - f$ steps, gives $\Omega(f(n - f))$. The upper bound is a shared coin with constant agreement probability in which processes record their coin-flip votes in single-writer registers and use one multi-writer register to announce termination; analysing the executions as a stochastic process with Kolmogorov's inequality bounds its total work by $O(n^2)$, and plugging the coin into the Aspnes–Herlihy consensus framework gives the algorithm.

Key unstated prerequisites needed before this node is ready for formalization:

- A probabilistic layered execution model for shared memory with a strong adversary, including potence and valence with error probabilities.
- The isoperimetric inequality on product probability spaces and its use for one-round coin-flipping games.
- Kolmogorov's maximal inequality for sums of independent random variables.
- The Aspnes–Herlihy reduction of randomized consensus to a shared coin with constant agreement probability.

## Depends on

- [Ben-Or's randomized consensus](../ben-or-s-randomized-consensus.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Aspnes's lower bound on coin flips for randomized consensus against an adaptive adversary](aspnes-coin-flipping-lower-bound.md)

## Proof depends on

- [Ben-Or's randomized consensus](../ben-or-s-randomized-consensus.md)
- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Aspnes's lower bound on coin flips for randomized consensus against an adaptive adversary](aspnes-coin-flipping-lower-bound.md)
- [Aspnes–Herlihy randomized consensus from atomic registers in polynomial expected time](aspnes-herlihy-fast-randomized-consensus.md)
- [Valency arguments for consensus](../../shared-memory-objects/valency-arguments-for-consensus.md)

## Sources

- Hagit Attiya and Keren Censor, "Tight bounds for asynchronous randomized consensus", *Journal of the ACM* 55(5), 2008, 26 pages, [https://doi.org/10.1145/1411509.1411510](https://doi.org/10.1145/1411509.1411510) (main result, stated in the abstract: total step complexity $\Theta(n^2)$ with multi-writer multi-reader registers).
- Hagit Attiya and Keren Censor, "Tight bounds for asynchronous randomized consensus", *Proceedings of the 39th Annual ACM Symposium on Theory of Computing (STOC 2007)*, 2007, 155–164, [https://doi.org/10.1145/1250790.1250814](https://doi.org/10.1145/1250790.1250814) (preliminary version: Section 2 for the layered model with a strong adversary; Theorem 12 for the lower bound; Section 5 and Theorem 18 for the algorithm).

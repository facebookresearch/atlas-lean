# Aspnes–Attiya–Censor-Hillel logarithmic max registers and polylogarithmic counters

An $m$-valued max register has a linearizable wait-free implementation from one-bit registers with at most $\lceil \log_2 m \rceil$ register operations per read or write, which is optimal for $m \le 2^{n-1}$; it yields counters with polylogarithmic step complexity.

**Theorem (Aspnes, Attiya and Censor-Hillel, 2012).** Let $m \ge 1$. A *max register* with values in $\{0, \dots, m-1\}$ and initial value $0$ supports $\mathrm{WriteMax}(v)$ and $\mathrm{ReadMax}$, where $\mathrm{ReadMax}$ returns the largest value written by a $\mathrm{WriteMax}$ linearized before it, or $0$ if there is none. Base objects are atomic multi-writer multi-reader registers.

1. For every $k \ge 0$ there is a linearizable implementation $\mathrm{MaxReg}_k$ of a max register with $2^k$ values from one-bit registers, for any number of processes, in which every $\mathrm{ReadMax}$ performs exactly $k$ register reads and every $\mathrm{WriteMax}$ performs at most $k$ register operations. Hence an $m$-valued max register costs at most $\lceil \log_2 m \rceil$ register operations per operation.
2. There is a linearizable implementation of an $m$-valued unit-increment counter (initial value $0$, operations increment and read, used only in executions with at most $m - 1$ increments, so that the count never leaves $\{0, \dots, m - 1\}$; behaviour beyond the range is not specified) for $n$ processes in which a read takes $O(\min(\log m, n))$ register operations and an increment takes $O(\min(\log n \log m, n))$ register operations; for polynomially many increments, an increment takes $O(\log^2 n)$ steps.
3. Conversely, for every deterministic solo-terminating implementation from atomic registers, by $n$ processes, of a linearizable max register with $m$ values, some $\mathrm{ReadMax}$ operation takes at least $\min(\lceil \log_2 m \rceil, n-1)$ register operations.

## Expansion

The upper bound is recursive. A max register with values in $[0, 2m)$ is built from a one-bit *switch* register and two max registers $\mathit{left}$ (values $[0,m)$) and $\mathit{right}$ (values $[0,m)$, representing $[m,2m)$): $\mathrm{WriteMax}(v)$ with $v < m$ writes to $\mathit{left}$ only if the switch is still $0$; with $v \ge m$ it writes $v - m$ to $\mathit{right}$ and then sets the switch; $\mathrm{ReadMax}$ reads the switch and recurses into one side. Lemma 2.1 proves linearizability of this composition by ordering operations into left, switch and right groups; a balanced tree of depth $k$ gives part 1 (Theorem 2.2). Counters (Section 3) store, at each node of a binary tree over the processes, a max register holding the sum of its children's counts; an increment updates the $O(\log n)$ max registers on its leaf-to-root path, and a read reads the root.

The lower bound (Theorem 6.1) is a covering argument restricted to executions in which processes $p_1, \dots, p_{n-1}$ perform $\mathrm{WriteMax}$ operations with inputs in a restricted range followed by one $\mathrm{ReadMax}$ by $p_0$; one shows the worst-case read cost $T(m,n)$ satisfies a recurrence giving $\min(\lceil \log_2 m \rceil, n-1)$. The paper also gives an unbounded max register with cost $\min(2\lceil \log_2(v+1) \rceil + 1, O(n))$ for value $v$ (Theorem 2.3) and a construction of wait-free data structures from monotone circuits (Section 4).

Key unstated prerequisites needed before this node is ready for formalization:

- Sequential specification of max registers and of unit-increment counters, and linearizability of their implementations
- The recursive switch construction and the proof of its linearizability by composing linearizations of the components
- Solo termination and covering arguments over atomic registers for the matching lower bound

## Depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)

## Proof depends on

- [The asynchronous shared-memory model](../../shared-memory-objects/the-asynchronous-shared-memory-model.md)
- [Progress conditions for concurrent implementations](../../shared-memory-objects/progress-conditions-for-concurrent.md)
- [Linearizability](../../shared-memory-objects/linearizability.md)
- [A wait-free atomic snapshot](../../shared-memory-objects/a-wait-free-atomic-snapshot.md)

## Sources

- James Aspnes, Hagit Attiya and Keren Censor-Hillel, "Polylogarithmic concurrent data structures from monotone circuits", *Journal of the ACM* 59(1), 2012, Article 2, pp. 2:1–2:24, [https://doi.org/10.1145/2108242.2108244](https://doi.org/10.1145/2108242.2108244) (main results, stated in the abstract).
- James Aspnes, Hagit Attiya and Keren Censor-Hillel, "Polylogarithmic Concurrent Data Structures from Monotone Circuits", authors' journal manuscript, [http://cs-www.cs.yale.edu/homes/aspnes/papers/podc2009-jacm.pdf](http://cs-www.cs.yale.edu/homes/aspnes/papers/podc2009-jacm.pdf) (Lemma 2.1; Theorems 2.2, 2.3, 3.2 and 6.1).

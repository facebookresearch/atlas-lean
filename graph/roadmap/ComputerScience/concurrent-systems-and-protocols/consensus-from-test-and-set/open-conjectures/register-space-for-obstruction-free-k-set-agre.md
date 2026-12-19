# Register space complexity of obstruction-free and randomized k-set agreement

How many shared read/write registers must an obstruction-free protocol, or a randomized wait-free one, use to solve $k$-set agreement among $n > k$ asynchronous processes? For consensus the answer is exactly $n$, but for $2 \le k \le n - 2$ the best known lower and upper bounds differ by roughly a factor of $k$.

Consider $n$ asynchronous processes that communicate only through atomic multi-writer multi-reader read/write registers of unbounded size. Each process starts with an input from $\{0, 1, \dots, k\}$, and a protocol solves $k$-set agreement if every output is the input of some process (validity) and at most $k$ distinct values are output (agreement). For $1 \le x \le k$, a protocol is $x$-obstruction-free if, in every execution in which from some point on at most $x$ processes take steps, every process that keeps taking steps eventually returns; processes that stop taking steps, or never start, are not required to return. For $x = 1$ this is obstruction-freedom. Let $s_x(n, k)$ be the least number of registers used by an $x$-obstruction-free protocol for $k$-set agreement among $n > k$ processes. Ellen, Gelashvili and Zhu prove

$$
\left\lfloor \frac{n - x}{k + 1 - x} \right\rfloor + 1 \le s_x(n, k) \le n - k + x ,
$$

where the upper bound comes from earlier protocols. The question is to determine $s_x(n, k)$ exactly; in particular, whether $s_1(n, k) = n - k + 1$ for all $1 \le k < n$. Since Ellen, Gelashvili and Zhu show that register lower bounds for obstruction-free protocols also hold for protocols with nondeterministic solo termination, the lower bound $\lfloor (n-1)/k \rfloor + 1$ applies to randomized wait-free $k$-set agreement as well.

## What would settle it

A protocol with fewer than $n - k + x$ registers for some $n, k, x$ with $2 \le k$ would lower the upper bound; a lower-bound argument showing that $n - k + x$ registers are necessary would settle the question for those parameters. For $k = 1$ both bounds equal $n$, and for $k = n - 1$ and $x = 1$ both equal $2$, so the open range is $2 \le k \le n - 2$.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. The lower bound is proved by a simulation in which $k + 1$ processes simulate a protocol that uses too few registers and thereby solve $k$-set agreement deterministically and wait-free, which is impossible ([wait-free set agreement is impossible](../../shared-memory-objects/iterated-immediate-snapshot-and-set-agreement/wait-free-k-set-agreement-is-impossible-in-iterated-immediate-snapshot.md)). For consensus ($k = 1$) this gives exactly $n$ registers for obstruction-free and randomized wait-free protocols, so the space question for randomized consensus is closed.

## Depends on

None.

## Proof depends on

- [Wait-free k-set agreement is impossible in iterated immediate snapshot](../../shared-memory-objects/iterated-immediate-snapshot-and-set-agreement/wait-free-k-set-agreement-is-impossible-in-iterated-immediate-snapshot.md)

## Sources

- F. Ellen, R. Gelashvili, L. Zhu, "Revisionist Simulations: A New Approach to Proving Space Lower Bounds", PODC 2018, DOI 10.1145/3212734.3212749, arXiv:1711.02455v3 (abstract: "Determining the space complexity of x-obstruction-free k-set agreement for x ≤ k is an open problem").
- Z. Bouzid, M. Raynal, P. Sutra, "Anonymous obstruction-free (n,k)-set agreement with n−k+1 atomic read/write registers", OPODIS 2015.

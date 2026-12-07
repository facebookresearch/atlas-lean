# Brodal–Fagerberg update-query I/O lower bound for external-memory dictionaries

In the comparison-based external-memory model, any dictionary achieving sub-logarithmic amortized insertion I/Os must pay a compensating lower bound on worst-case point-query I/Os, delimiting the fundamental update–query frontier spanned by B-trees, $B^\varepsilon$-trees, and LSM-trees.

Consider any comparison-based external-memory dictionary in the [external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md) with block size $B \ge 2$ and internal memory size $M \ge 2B$ supporting insertions and membership queries on $N > M$ keys. Suppose a sequence of $N$ insertions into an initially empty dictionary performs at most $\delta \cdot (N / B)$ I/Os in total (amortized $\delta / B$ I/Os per insertion) for a parameter $\delta > 0$.

**Theorem (Brodal and Fagerberg, Theorem 1.1).**

**1. Few-I/O regime (Lemma 2.2).** For any $\delta > 0$ and $N > M$, there exists a membership query requiring

$$
\Omega\!\left(\frac{N}{M \cdot (M/B)^{O(\delta)}}\right)
$$

I/Os.

**2. Many-I/O regime (Lemma 2.4).** Whenever $B \ge \delta \log_2^3 N$ and $N \ge M^2$, there exists a membership query requiring

$$
\Omega\!\left(\log_{\delta \log_2^2 N} \frac{N}{M}\right)
$$

I/Os.

## Proof sketch

For (1), an adversary maintains all inserted elements at nodes of an infinite binary tree so that elements in memory and elements within any single disk block are pairwise ordered (neither is an ancestor of the other), ensuring every block read increases the total element depth sum $\sum_{i=1}^N d(v(e_i))$ by at most $2B + B \log_2(M/B)$ via concavity of $\log$. After $\delta N/B$ block reads, the average depth is at most $\log_2 M + O(\delta \log_2(M/B))$, forcing some tree node to hold $\Omega(N / (M(M/B)^{O(\delta)}))$ pairwise unordered elements stored in distinct blocks, all of which a query must probe (Lemma 2.2). For (2), the adversary recursively partitions the insertion stream into $K = \Theta(\log_{\delta \log^2 N}(N/M))$ nested sparse segments where few I/Os touch earlier samples, and uses a probabilistic Chernoff argument (Lemmas 2.3 and 2.4) to exhibit an uncompared consecutive antichain of size $K$ occupying $K$ distinct disk blocks.

## Depends on

- [The external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md)

## Proof depends on

- [The external-memory model](../../../algorithmic-models-and-classical-problems/parallel-and-memory-hierarchy-algorithms/external-memory-algorithms/the-external-memory-model.md)

## Sources

- G. S. Brodal and R. Fagerberg, "Lower Bounds for External Memory Dictionaries", *Proceedings of the 14th Annual ACM-SIAM Symposium on Discrete Algorithms (SODA '03)*, 2003, pp. 546–554, [https://cs.au.dk/~gerth/papers/soda03.pdf](https://cs.au.dk/~gerth/papers/soda03.pdf), Section 1 (Theorem 1.1) and Section 2 (Lemmas 2.2, 2.3, and 2.4).

# Bringmann's near-linear pseudopolynomial subset sum

Bringmann's randomized algorithm decides subset sum for $n$ positive integers and target $t$ in $\tilde O(n + t)$ time, computing all attainable sums up to $t$ by color coding and sumset computations with the fast Fourier transform.

**Theorem (Bringmann, 2017).** Let $Z$ be a multiset of $n \ge 1$ positive integers and $t \ge 1$ an integer target, all given in binary, and let $\mathcal{S}(Z, t)$ be the set of sums $\sum_{x \in Y} x \le t$ of sub-multisets $Y \subseteq Z$ (including $0$ for $Y = \emptyset$). Let $\ell$ be the total encoding length of the input. There is a randomized algorithm on the word RAM with words of $\Theta(\log(n + t))$ bits, which first reads the input and discards every element larger than $t$ (in $O(\ell)$ time) and then runs in

$$
O\big((n + t)\,(\log(n + t))^{c}\big)
$$

worst-case time for an absolute constant $c$, and outputs a set $S \subseteq \mathcal{S}(Z, t)$ that contains every element of $\mathcal{S}(Z, t)$ with probability at least $1/2$. In particular it decides whether $t \in \mathcal{S}(Z,t)$ with one-sided error: a "yes" answer is always correct, and a "no" answer is wrong with probability at most $1/2$; running it $\lceil c' \log_2(n + t) \rceil$ times independently makes the error at most $(n + t)^{-c'}$. If all elements are promised to be at most $t$, the total time is $O\big((n + t)(\log(n+t))^{c}\big)$.

## Expansion

The basic operation is the capped sumset $A \oplus_t B = \{a + b \le t : a \in A, b \in B\}$ of two subsets of $\{0, \dots, t\}$, computed by multiplying their indicator polynomials with the FFT in $O(t \log t)$ time. The elements of $Z$ (all at most $t$ after filtering) are partitioned by size into $O(\log n)$ layers $Z_\ell$ with elements in $(t/2^{\ell}, t/2^{\ell - 1}]$ (the last layer collecting all elements at most $t/n$), and a sub-multiset of $Z_\ell$ with sum at most $t$ has fewer than $2^{\ell}$ elements. Bringmann's algorithm uses a two-stage colour-coding scheme on each layer: the layer is first split randomly into a number of groups proportional to its cardinality bound, so that with high probability every group contains only polylogarithmically many elements of a fixed solution; within each group, a colour-coding step for subsets of polylogarithmic size computes the attainable sums with a cap adapted to the group, and the group results are combined by capped sumsets in a balanced tree. The parameters are chosen so that the work on each layer, including the repetitions needed for the success probability, is $O(t\, \mathrm{polylog}(n + t))$ and the layers are combined by $O(\log n)$ further sumsets. Every set the algorithm forms consists of genuine subset sums, which gives the one-sided error.

Key unstated prerequisites needed before this node is ready for formalization:

- Capped sumsets of subsets of $\{0, \dots, t\}$ via polynomial multiplication with the fast Fourier transform in $O(t \log t)$ word operations.
- The layer bound: a sub-multiset of $Z_\ell$ with sum at most $t$ has fewer than $2^{\ell}$ elements.
- The two-stage colour-coding lemma of the source, with its probability estimate and per-layer cost bound.
- Soundness: every element output is the sum of an actual sub-multiset, so errors are one-sided.

## Depends on

- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [The word-RAM model](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)
- [Cost bound for FFT linear convolution](../../../algebraic-and-numerical-algorithms/fast-fourier-transform/fft-linear-time-le.md)

## Sources

- K. Bringmann, "A Near-Linear Pseudopolynomial Time Algorithm for Subset Sum", Proceedings of the Twenty-Eighth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2017), 1073–1084, [https://doi.org/10.1137/1.9781611974782.69](https://doi.org/10.1137/1.9781611974782.69) (main theorem, the randomized $\tilde O(n + t)$-time algorithm, stated in Section 1; the two-stage colour-coding algorithm and its analysis in Section 3).

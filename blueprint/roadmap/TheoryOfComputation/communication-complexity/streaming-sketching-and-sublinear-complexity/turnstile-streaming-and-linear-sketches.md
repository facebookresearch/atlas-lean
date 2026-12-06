# Turnstile streaming model and linear sketches

In the turnstile streaming model, a stream applies signed coordinate updates $(i_t, \Delta_t)$ to a frequency vector $x \in \mathbb{Z}^n$; a linear sketch maintains $S x \in \mathbb{R}^r$ under a randomized matrix $S$, supporting both insertions and deletions.

## Definition

Let $n \ge 1$ and $M \ge 1$ be integers. A *turnstile stream* is a sequence of updates $(i_1, \Delta_1), \dots, (i_m, \Delta_m)$ with $i_t \in \{1, \dots, n\}$ and $\Delta_t \in \mathbb{Z}$ maintaining an implicit frequency vector $x \in \mathbb{Z}^n$ initialized at $0$ via $x_{i_t} \leftarrow x_{i_t} + \Delta_t$, subject to the coordinate bound $\|x\|_\infty \le M$ at every prefix of the stream (the *strict turnstile* model additionally enforces $x_i \ge 0$ for all $i$ at every prefix of the stream, while the *cash-register* model restricts $\Delta_t > 0$).

A *linear sketch* of dimension $r \ge 1$ over a ring $R$ (typically $\mathbb{R}$ or $\mathbb{Z}/q\mathbb{Z}$) draws a random matrix $S \in R^{r \times n}$ from a distribution $\mathcal{D}$, updates its state $y \in R^r$ on each update $(i, \Delta)$ by $y \leftarrow y + \Delta \cdot S e_i$ so that at the end of the stream $y = S x$, and answers queries using a recovery map $g(S, S x)$. Linearity ensures composability: sketches of two streams add as $S(x + x') = S x + S x'$.

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency moment of a stream](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/freq-moment.md)

## Proof depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency moment of a stream](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/freq-moment.md)

## Background

- [The Count-Min sketch](../../../ComputerScience/randomized-algorithms/streaming-and-memory-hierarchy-models/the-count-min-sketch.md): The Count-Min sketch is a nonnegative linear sketch for cash-register streams.

## Sources

- S. Muthukrishnan, "Data streams: algorithms and applications", *Foundations and Trends in Theoretical Computer Science* 1(2):117–236, 2005, Section 4.1, [https://doi.org/10.1561/0400000002](https://doi.org/10.1561/0400000002).
- Y. Li, H. L. Nguyen, and D. P. Woodruff, "Turnstile streaming algorithms might as well be linear sketches", *Proceedings of the 46th Annual ACM Symposium on Theory of Computing (STOC)*, pp. 174–183, 2014, [https://doi.org/10.1145/2591796.2591812](https://doi.org/10.1145/2591796.2591812).

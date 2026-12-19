# Summable occupancy profiles for the supermarket model

An occupancy profile records queue lengths by thresholds. In a system of $n\ge 1$
queues with lengths $z_1,\ldots,z_n$ in $\{0,1,\ldots\}$, its coordinate at
level $i\ge 1$ is

$$
q_i^{(n)}=\frac{1}{n}\#\{j:1\le j\le n,\ z_j\ge i\}.
$$

The state space for the limiting profiles is

$$
Y=\left\{q=(q_i)_{i\ge1}: 1\ge q_1\ge q_2\ge\cdots\ge0,\quad
\sum_{i\ge1}q_i<\infty\right\}.
$$

Use the $\ell^1$ distance $\|q-p\|_1=\sum_{i\ge1}|q_i-p_i|$ on $Y$.
In the notation of the supermarket equations, $q_i$ is $s_i$ for $i\ge1$;
the constant $q_0=1$ is understood, not a coordinate in the norm. Empty
queues throughout the system give the zero profile in $Y$.

For positive real weights $w=(w_i)_{i\ge1}$, the weighted space $\ell^1_w$
consists of the real sequences $u=(u_i)_{i\ge1}$ for which the norm
$\|u\|_{1,w}=\sum_{i\ge1}w_i|u_i|$ is finite.

## Depends on

- [Supermarket queueing model SQ(d) and mean-field tail ODEs](supermarket-queueing-model-sq-d.md)
- [Real sequences](../../../../Analysis/sequences-and-series/limits-of-real-sequences/real-sequence.md)
- [Convergence of a series in order](../../../../Analysis/sequences-and-series/convergence/convergence-tests/riemann-rearrangement-theorem/ordered-has-sum.md)

## Sources

- D. Rutten and D. Mukherjee, [*Load Balancing Under Strict Compatibility Constraints*](https://www.debankur-mukherjee.com/publication/rm20), *Mathematics of Operations Research*, Articles in Advance (2022), pp. 5–6, notation before §2 and the definitions of $q$ and $Y$ in §2 (norms, indexing and occupancy space).
- M. Mitzenmacher, [*The Power of Two Choices in Randomized Load Balancing*](https://www.eecs.harvard.edu/~michaelm/postscripts/tpds2001.pdf), *IEEE Transactions on Parallel and Distributed Systems* 12(10) (2001), §2.1, p. 1096 (tail fractions, the empty state and the boundary in (1)).

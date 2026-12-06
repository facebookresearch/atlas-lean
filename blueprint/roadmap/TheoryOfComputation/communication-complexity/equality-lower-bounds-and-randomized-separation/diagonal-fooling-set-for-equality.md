# Diagonal fooling set for equality

For every integer $n \ge 0$, the diagonal $S_n = \{(x, x) : x \in \{0,1\}^n\}$ is a $1$-fooling set of size $2^n$ for $\mathrm{EQ}_n$, forcing at least $2^n$ monochromatic-$1$ rectangles and yielding $D(\mathrm{EQ}_n) \ge n$ via the fooling-set bound.

## Statement

For every $n \in \mathbb{N}$, define the diagonal set

$$
S_n = \{(x, x) : x \in \{0,1\}^n\} \subseteq \{0,1\}^n \times \{0,1\}^n.
$$

Then $|S_n| = 2^n$ and $S_n$ is a $1$-fooling set for $\mathrm{EQ}_n$. Consequently, every cover of $\mathrm{EQ}_n^{-1}(1)$ by monochromatic-$1$ rectangles has size at least $2^n$, and applying the fooling-set lower bound gives $D(\mathrm{EQ}_n) \ge n$.

## Proof

The map $x \mapsto (x, x)$ is a bijection from $\{0,1\}^n$ onto $S_n$, so $|S_n| = 2^n$. For every $(x, x) \in S_n$, $\mathrm{EQ}_n(x, x) = 1$. For any two distinct elements $(x, x), (y, y) \in S_n$, we have $x \ne y$, so both off-diagonal cross-pairs satisfy $\mathrm{EQ}_n(x, y) = 0 \ne 1$ and $\mathrm{EQ}_n(y, x) = 0 \ne 1$. Thus $S_n$ is a $1$-fooling set of cardinality $2^n$. Because leaf rectangles are monochromatic, no single $1$-leaf rectangle can contain two distinct elements of $S_n$, forcing at least $2^n$ distinct $1$-leaves; since a protocol tree of depth $d$ has at most $2^d$ leaves, $2^d \ge 2^n$ and hence $D(\mathrm{EQ}_n) \ge n$.

## Depends on

- [Equality function](../deterministic-communication-protocols/eq-fn.md)
- [Fooling set](../deterministic-communication-protocols/is-fooling-set.md)

## Proof depends on

- [Equality function](../deterministic-communication-protocols/eq-fn.md)
- [Fooling set](../deterministic-communication-protocols/is-fooling-set.md)
- [Fooling-set bound on rectangle covers](../fooling-sets-and-rectangle-covers/fooling-card-le.md)
- [Fooling-set lower bound for the communication complexity](../deterministic-communication-protocols/card-le-two-pow-comm-complexity.md)
- [A protocol of depth $d$ has at most $2^d$ leaves](../deterministic-communication-protocols/card-leaves-le.md)
- [Leaf rectangles are monochromatic](../deterministic-communication-protocols/eq-of-transcript-eq.md)

## Background

- [Lower bound for equality](../deterministic-communication-protocols/lt-depth-of-computes-eq-fn.md): Adding one $0$-leaf for $n \ge 1$ sharpens this argument to $D(\mathrm{EQ}_n) \ge n + 1$.

## Sources

- E. Kushilevitz and N. Nisan, *Communication Complexity*, Cambridge University Press, 1997, Section 1.3, [https://doi.org/10.1017/CBO9780511574948](https://doi.org/10.1017/CBO9780511574948).
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Section 13.2.1, [https://doi.org/10.1017/CBO9780511804090](https://doi.org/10.1017/CBO9780511804090).

# Rothemund-Winfree theorem: Omega(log n / log log n) tile types are necessary to self-assemble an n x n square

In the abstract tile assembly model at temperature two, uniquely assembling an n by n square requires at least on the order of log n over log log n tile types for almost all n, because a tile set is a short program describing n.

Let a tile assembly system at temperature $2$ consist of a finite set $T$ of square tile types with glue labels and strengths, a seed tile, and attachment allowed when the total strength of matching glues is at least $2$. Let $K(n)$ be the minimal number of tile types of a system whose unique terminal assembly has shape the $n\times n$ square, and let $\varepsilon>0$.

**Theorem (Rothemund and Winfree, 2000).** Under the hypotheses above, for all $n$ outside a set of upper density at most $\varepsilon$, with a constant $c>0$ depending only on $\varepsilon$:

$$
K(n)\ \ge\ c\,\frac{\log n}{\log\log n}.
$$

The same paper gives systems with $O(\log n)$ tile types, built from binary counters; the lower bound uses only that $n$ can be recovered from the tile set.

## Depends on

None.

## Proof depends on

- [Most strings are incompressible](../../../../TheoryOfComputation/kolmogorov-complexity/incompressible-strings-and-kolmogorov-complexity/card-compressible-lt.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Abstract tile assembly model, temperature, unique terminal assemblies and squares.
2. Encoding a tile set of $K$ types as a binary string of length $O(K\log K)$ from which $n$ is computable.
3. Kolmogorov incompressibility: most $n$ have complexity at least $\log n-O(1)$.
4. Comparison yields the lower bound; counter constructions give the $O(\log n)$ upper bound.

## Sources

- [P. W. K. Rothemund and E. Winfree, *The program-size complexity of self-assembled squares*, Proceedings of the 32nd Annual ACM Symposium on Theory of Computing (2000), 459-468.](https://doi.org/10.1145/335305.335358)

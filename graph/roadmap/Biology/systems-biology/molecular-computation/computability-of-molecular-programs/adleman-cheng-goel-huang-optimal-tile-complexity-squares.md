# Adleman-Cheng-Goel-Huang theorem: n x n squares self-assemble with Theta(log n / log log n) tile types

For every n there is a temperature-two tile system with order log n over log log n tile types that uniquely assembles an n by n square, matching the program-size lower bound up to a constant.

Let tile assembly systems at temperature $2$ be as in the abstract tile assembly model, and let $K(n)$ be the minimal number of tile types of a system whose unique terminal assembly is the $n\times n$ square.

**Theorem (Adleman, Cheng, Goel and Huang, 2001).** Under the hypotheses above, there is a constant $C$ such that for every $n\ge3$ some tile system with at most $C\log n/\log\log n$ tile types uniquely assembles the $n\times n$ square; together with the Rothemund-Winfree bound:

$$
K(n)=\Theta\Bigl(\frac{\log n}{\log\log n}\Bigr)\quad\text{for almost all }n .
$$

The upper bound holds for every $n$; the matching lower bound holds outside a set of $n$ of arbitrarily small density, so the asymptotic equality is stated for almost all $n$.

## Depends on

None.

## Proof depends on

- [Rothemund-Winfree theorem: Omega(log n / log log n) tile types are necessary to self-assemble an n x n square](rothemund-winfree-program-size-self-assembled-squares.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Tile assembly at temperature two and assembly of squares.
2. Base conversion: a seed row encodes $n$ in base $b\approx\log n/\log\log n$ using $O(b)$ tile types.
3. Counters that unpack digits and fill the square, and the tile count analysis.
4. Matching with the incompressibility lower bound.

## Sources

- [L. Adleman, Q. Cheng, A. Goel and M.-D. Huang, *Running time and program size for self-assembled squares*, Proceedings of the 33rd Annual ACM Symposium on Theory of Computing (2001), 740-748.](https://doi.org/10.1145/380752.380881)

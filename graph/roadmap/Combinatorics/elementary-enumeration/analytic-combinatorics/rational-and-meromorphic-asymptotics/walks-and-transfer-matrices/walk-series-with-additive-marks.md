# Walk series with additive marks

Let $M$ be a matrix indexed by a finite state set $S$, with mark $f(u,v)\in\mathbb Z^d$ assigned to each ordered pair. Write $y^k=\prod_{r=1}^dy_r^{k_r}$ and set $B(y)_{uv}=M_{uv}y^{f(u,v)}$. For a walk $x=(x_0,\ldots,x_n)$, record its total mark as the sum of its step marks, and weight it by the product of its matrix entries. Then the series for walks from $i$ to $j$ is

$$
\sum_{n\ge0}z^n\sum_{x_0=i,\,x_n=j}\left(\prod_{t=1}^n M_{x_{t-1},x_t}\right)y^{\sum_{t=1}^n f(x_{t-1},x_t)}=[(I-zB(y))^{-1}]_{ij}.
$$

Read the identity as a formal series in $z$ with Laurent polynomial coefficients in the mark variables.

## Proof depends on

- [Powers of a weighted adjacency matrix sum the weights of walks](../../../../../GraphTheory/algebraic-graph-theory/part-01/adj-matrix-pow-weighted-walk-sum.md)
- [Walk length generating functions](walk-length-resolvent.md)

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge University Press, 2024, [§12.4, marked transfer-matrix identity before Example 12.10, p. 410](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=410); [§6.1, Laurent polynomial convention, p. 151](https://acsvproject.com/PemantleWilsonMelczer23.pdf#page=151).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.5.1, profile marking, printed p. 340 (single edge mark)](https://ac.cs.princeton.edu/home/AC.pdf).

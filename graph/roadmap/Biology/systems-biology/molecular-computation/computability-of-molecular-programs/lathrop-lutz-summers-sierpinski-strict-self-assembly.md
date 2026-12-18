# Lathrop-Lutz-Summers theorem: the discrete Sierpinski triangle does not strictly self-assemble

No tile assembly system strictly self-assembles the discrete Sierpinski triangle, although the triangle appears as a pattern of a simple tile set; a fibered variant of the same fractal dimension does strictly self-assemble.

Let the discrete Sierpinski triangle be $\mathbf S=\{(x,y)\in\mathbb N^2:\ \binom{x+y}{x}\ \text{is odd}\}$. A tile assembly system strictly self-assembles a set $X\subseteq\mathbb Z^2$ if every terminal assembly has domain exactly $X$, and weakly self-assembles $X$ if, for some set of black tile types, every terminal assembly places black tiles exactly on $X$.

**Theorem (Lathrop, Lutz and Summers, 2009).** Under the hypotheses above, no tile assembly system, at any temperature, strictly self-assembles $\mathbf S$; in contrast $\mathbf S$ weakly self-assembles, and a fibered Sierpinski triangle $\mathbf T\supseteq\mathbf S$ with the same fractal dimension strictly self-assembles:

$$
\nexists\ \mathcal T\ \text{with}\ \operatorname{dom}\alpha=\mathbf S\ \text{for every terminal assembly}\ \alpha\ \text{of}\ \mathcal T,\qquad \dim_\zeta(\mathbf T)=\dim_\zeta(\mathbf S)=\log_2 3 .
$$

The obstruction is informational: the triangle's subtriangles are joined through single points, so a finite tile set cannot transmit the unbounded information needed to stop growth correctly.

## Depends on

- [The discrete Sierpiński triangle](../../../../Combinatorics/combinatorics-on-words/finite-words/ulam-words/discrete-sierpinski.md)

## Proof depends on

- [The discrete Sierpiński triangle](../../../../Combinatorics/combinatorics-on-words/finite-words/ulam-words/discrete-sierpinski.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Strict and weak self-assembly of infinite sets in the abstract tile assembly model.
2. The discrete Sierpinski triangle and its self-similar decomposition through single connecting points.
3. Information-flow argument: bounded glue information across cut points forces assemblies to leave $\mathbf S$ or stop early.
4. Construction of the fibered Sierpinski triangle and computation of its zeta-dimension.

## Sources

- [J. I. Lathrop, J. H. Lutz and S. M. Summers, *Strict self-assembly of discrete Sierpinski triangles*, Theoretical Computer Science 410(4-5) (2009), 384-405.](https://doi.org/10.1016/j.tcs.2008.09.062)

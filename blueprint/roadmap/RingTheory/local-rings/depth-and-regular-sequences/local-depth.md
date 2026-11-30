# Depth of a module over a local ring

Let $(R, \mathfrak m)$ be a local ring and $M$ an $R$-module. The *depth* of $M$ is the
[$\mathfrak m$-depth](ideal-depth.md) of $M$:

$$
\operatorname{depth} M = \sup\{n \in \mathbb N_{\infty} :
\operatorname{Ext}^i_R(R/\mathfrak m, M) = 0 \text{ for all } i < n\}
\in \{0, 1, \ldots, \infty\}.
$$

For $R$ Noetherian and $M$ nonzero and finitely generated it is the length of a maximal
$M$-regular sequence in $\mathfrak m$, which is how the cited source defines it.

## Sources

- The Stacks Project, Section 10.72 (Depth), Definition 10.72.1, <https://stacks.math.columbia.edu/tag/00LE>.

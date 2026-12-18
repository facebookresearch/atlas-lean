# Least-index reply map for the max-quadratic witness

Let $d$ and $m$ be integers with $1\le m\le d$, and let $\alpha,\gamma>0$. For $x\in\mathbb R^d$, write $x_j$ for its $j$th coordinate and let $i(x)$ be the smallest index in $\{1,\ldots,m\}$ for which $x_{i(x)}=\max_{1\le j\le m}x_j$. The least-index reply map is $G:\mathbb R^d\to\mathbb R^d$ given by $G(x)=\alpha x+\gamma e_{i(x)}$, where $e_i$ has $i$th coordinate $1$ and all other coordinates $0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Sébastien Bubeck, "Convex Optimization: Algorithms and Complexity", Foundations and Trends in Machine Learning 8(3–4), 2015, doi:10.1561/2200000050, arXiv:1405.4980v2, Section 3.5, proof of Theorem 3.13, oracle construction, p. 281.

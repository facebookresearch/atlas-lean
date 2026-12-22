# Degree cutoff for marked finite-subset series

Let $(X,w)$ be a combinatorial class with no size-zero objects and marks $\xi:X\to\mathbb N^d$. For $m\in\mathbb N$, let $X^{(\le m)}=\{x\in X\mid w(x)\le m\}$. Write $H$ and $H^{(\le m)}$ for the ordinary marked series of $X$ and $X^{(\le m)}$, and write $A$ and $A^{(\le m)}$ for the ordinary marked series of their finite subsets, including the empty subset, with sizes and marks added over the members. Then in $R[[t]]$, where $R=\mathbb Q[u_1,\ldots,u_d]$,

$$H=H^{(\le m)}+O(t^{m+1}),\qquad A=A^{(\le m)}+O(t^{m+1}).$$

Here $O(t^{m+1})$ denotes a series whose coefficients through degree $m$ vanish. Thus both pairs of series have equal coefficients through degree $m$; in particular, every finite subset contributing in one of those degrees contains only members of size at most $m$.

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Finite-subset construction for unlabelled classes](../ordinary-symbolic-method/powerset-construction.md)

## Proof depends on

None.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof of the powerset rule, p. 29; marked extension in Theorem III.1 and its proof, pp. 165–166](https://ac.cs.princeton.edu/home/AC.pdf).

# Boundary-free witnesses for halfspace $k$-sets

Let $P\subset\mathbb R^d$ be finite, with $d\ge 1$. If a nonzero normal $a$ and a real threshold $b$ select $S=\{p\in P:a\cdot p>b\}$, there is a threshold $b'>b$ with the same selected set and no point of $P$ on $a\cdot x=b'$. Thus the opposite open side selects exactly $P\setminus S$. This holds for $S=\varnothing$ and for $S=P$, including when $P$ is empty.

## Depends on

- [Halfspace $k$-sets](halfspace-k-sets.md).

## Proof depends on

- A nonempty finite set of positive real numbers has a positive minimum.

## Proof outline

If $S$ is nonempty, choose $0<\varepsilon<\min_{p\in S}(a\cdot p-b)$; otherwise choose any $\varepsilon>0$. Put $b'=b+\varepsilon$. Every selected point still satisfies $a\cdot p>b'$, while an unselected point satisfies $a\cdot p\le b<b'$. The normal has not changed.

## Sources

- [D. M. Mount, *CMSC 754: Computational Geometry*, Spring 2020](https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf), Lecture 15, p. 95, the remark on points on the boundary of a halfplane. The finite-margin argument above gives the strict-side version in any dimension, including the empty selection.

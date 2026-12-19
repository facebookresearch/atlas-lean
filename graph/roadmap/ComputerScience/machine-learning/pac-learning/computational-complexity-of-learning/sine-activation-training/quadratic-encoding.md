# Quadratic equations for a semialgebraic formula

Let $S\subseteq\mathbb R^n$ be defined by a quantifier-free Boolean formula $\varphi(x_1,\ldots,x_n)$ over $0,1,+,\times,<,\leq,=$. Suppose its bit length is at most $L$, where $L\geq 3$. In time polynomial in $L$ and $n$, one can construct integer polynomials $f_1,\ldots,f_k$ of total degree at most two in $n+m$ variables such that

$$
x\in S \quad\Longleftrightarrow\quad
\exists y\in\mathbb R^m\;\; \forall j\in\{1,\ldots,k\},\quad f_j(x,y)=0.
$$

Both $m$ and $k$ are at most $3L$, and each coefficient has bit length at most $L$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. Schaefer and D. Štefankovič, [Fixed Points, Nash Equilibria, and the Existential Theory of the Reals](https://www.cs.rochester.edu/u/stefanko/Publications-new/J35.pdf), *Theory of Computing Systems* 60 (2017), pp. 172–193, §3.1, Lemma 3.2(i).

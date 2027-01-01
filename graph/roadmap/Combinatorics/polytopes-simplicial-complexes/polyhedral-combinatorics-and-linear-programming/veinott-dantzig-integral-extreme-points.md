# Veinott–Dantzig theorem on integral extreme points

An integral matrix with linearly independent rows has all its bases of determinant $\pm1$ exactly when, for every integral right-hand side, every extreme point of the set of its nonnegative solutions is integral.

Let $m,n\ge0$ and let $A\in\mathbb Z^{m\times n}$ have linearly independent rows, so $m\le n$. A *basis* of $A$ is a nonsingular $m\times m$ submatrix of $A$ formed by $m$ of its columns, and $A$ is *unimodular* if every basis has determinant $1$ or $-1$. For $b\in\mathbb R^m$ let

$$P(A,b)=\{x\in\mathbb R^n:\ Ax=b,\ x\ge0\}.$$

**Theorem.** The following are equivalent.

1. $A$ is unimodular.
2. For every $b\in\mathbb Z^m$, every extreme point of $P(A,b)$ lies in $\mathbb Z^n$.

When $m=0$ both conditions hold: the only basis is the empty matrix, of determinant $1$, and $P(A,b)=\{x\ge0\}$ has the single extreme point $0$.

## Context

Graduate polyhedral combinatorics. Veinott and Dantzig gave this short criterion for equality-form systems and derived from it the Hoffman–Kruskal characterization of totally unimodular matrices; it is the form in which unimodularity is used for programs with equality constraints, such as the Clar number program of benzenoid chemistry.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

The extreme points of $P(A,b)$ are its basic feasible solutions: $x$ with $x_N=0$ and $x_B=A_B^{-1}b\ge0$ for a basis $A_B$. If every basis has determinant $\pm1$, Cramer's rule makes $A_B^{-1}$ integral, so every extreme point is integral for integral $b$. Conversely, fix a basis $A_B$ and a unit vector $e_i$; choose an integral $z$ with $z+A_B^{-1}e_i\ge0$ and put $b=A_B(z+A_B^{-1}e_i)=A_Bz+e_i\in\mathbb Z^m$. The basic solution of $A_B$ for $b$ is feasible, hence an extreme point, hence integral, so $A_B^{-1}e_i$ is integral; thus $A_B^{-1}$ is integral, and $\det A_B\cdot\det A_B^{-1}=1$ with both integers forces $\det A_B=\pm1$.

## Sources

- Arthur F. Veinott, Jr. and George B. Dantzig, *Integral Extreme Points*, SIAM Review 10 (1968), no. 3, 371–372. <https://doi.org/10.1137/1010063>

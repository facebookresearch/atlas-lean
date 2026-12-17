# Rank-four extension of a partial group

A partial group is a set with a partially defined product and an element $1$ such that $1x=x1=x$ is defined for every $x$, cancellation holds in any equality of defined products with a common left or right factor, and $(xy)z=x(yz)$ whenever both sides are defined. An embedding of partial groups is an injective map preserving $1$ and all defined products; it need not preserve undefinedness. A partial group is symmetric if each $x$ has a unique $y$ with $xy=yx=1$.

Let a partial group $P$ be embedded in a partial group $Q$, and identify $P$ with its image. Put $P^0=\{1\}$, and for $0\le r<4$ let $P^{r+1}$ consist of the defined products in $Q$ of an element of $P^r$ with an element of $P$, in that order. Thus $P^1=P$. The partial group $Q$ is a rank-four extension of $P$ if its underlying set is $\bigcup_{r=0}^4 P^r$ and the following conditions hold:

- For positive integers $i,j$ with $i+j\le4$, every $x\in P^i$ and $y\in P^j$ have a defined product $xy\in P^{i+j}$.
- For $1\le i,j\le4$ with $i+j>4$, the product $xy$ is undefined if $x\in P^i\setminus P^{i-1}$ and $y\in P^j\setminus P^{j-1}$.
- For nonnegative integers $i,j,k$ with $i+j+k\le4$, if $x\in P^i$, $y\in P^j$, and $z\in P^k$, then both $(xy)z$ and $x(yz)$ are defined and equal.

## Depends on

None.

## Proof depends on

None.

## Sources

- Marcel Jackson, "The embeddability of ring and semigroup amalgams is undecidable", Journal of the Australian Mathematical Society (Series A) 69 (2000), doi:10.1017/S1446788700002214, Section 2, partial-group conventions on p. 277 and Definition 2.4 on p. 278.

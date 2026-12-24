# An orthogonal projection determines its subspace

Let $U$ and $V$ be linear subspaces of a real or complex inner product space $E$. Suppose both admit orthogonal projections: for $W=U,V$ and each $x\in E$, there is a vector $P_W x\in W$ with $x-P_W x$ orthogonal to $W$. Regard both projections as maps from $E$ to $E$. Then

$$
P_U=P_V \quad\Longleftrightarrow\quad U=V.
$$

Equality on the left means $P_U x=P_V x$ for every $x\in E$.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, [`Submodule.starProjection_inj`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Positive.lean#L552 "Submodule.starProjection_inj").

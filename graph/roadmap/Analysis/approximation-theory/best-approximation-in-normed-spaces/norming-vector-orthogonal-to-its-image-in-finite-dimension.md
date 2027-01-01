# If no scalar shift of the inclusion lowers the norm of a map from a nonzero finite-dimensional subspace, some norming unit vector is orthogonal to its image

Let $H$ be a complex Hilbert space whose inner product is conjugate-linear in its first entry and linear in its second. Let $F\subseteq H$ be a finite-dimensional subspace with $F\neq\{0\}$, let $J:F\to H$ be the inclusion, and let $S:F\to H$ be a bounded linear map. Norms of maps $F\to H$ are operator norms, with $F$ carrying the norm of $H$.

**Lemma.** Suppose $\|S-tJ\|\ge\|S\|$ for every $t\in\mathbb C$. Then there is a unit vector $z\in F$ with

$$
\|Sz\|=\|S\|\qquad\text{and}\qquad\langle z,Sz\rangle=0 .
$$

The hypothesis $F\neq\{0\}$ is needed: for $F=\{0\}$ the hypothesis holds and there is no unit vector. For $S=0$ every unit vector of $F$ works. All complex shifts $t$ are needed: for $S=iJ$ one has $\|S-tJ\|=|i-t|\ge1=\|S\|$ for every real $t$, while $\langle z,Sz\rangle=i$ for every unit $z$.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the norms $\|S\|$ and $\|S-tJ\|$.
- [Hilbert space](../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)

## Proof depends on

- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md), for the positive operator $S^\dagger S$ on $F$, and for the compression $B=i^\dagger S j:E\to E$ of $S$ to a subspace $E\subseteq F$, where $j:E\to F$ and $i=Jj:E\to H$ are the inclusions, so that $\langle u,Bu\rangle=\langle iu,S\,ju\rangle=\langle u,Su\rangle$ for $u\in E$.
- [Finite Rank Submodule is Compact Operator](../../operator-theory/compact-and-fredholm/finite-rank-closure/finite-rank-submodule-is-compact-operato.md): $S^\dagger S$ on the finite-dimensional space $F$ is a finite sum of rank-one maps over an orthonormal basis of $F$, hence compact.
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md), applied to the compact self-adjoint operator $S^\dagger S$ on $F$: an orthonormal eigenbasis, whose largest eigenvalue is $\|S\|^2$.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md), for the bound $|\langle z,Sz\rangle-\langle u,Su\rangle|\le2\|S\|\,\|w\|$ when $z=u+w$ is a unit vector with $u$ in the top eigenspace and $w$ orthogonal to it.
- [Numerical range](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/numerical-range.md) and the [Toeplitz–Hausdorff theorem](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/toeplitz-hausdorff.md), for convexity of the numerical range of the compression to the top eigenspace.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md), for compactness of unit spheres of finite-dimensional subspaces.
- [Strict separation of a point from a closed convex set](../../banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/strict-separation-of-a-point-from-a-closed-convex-set.md), in $\mathbb C$ viewed as $\mathbb R^2$.

## Expansion

- Formalize the lemma.

## Sources

- Derived here.

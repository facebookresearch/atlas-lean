# Best scalar approximation and maximal vector variance

Let $T$ be a bounded operator on a nonzero complex Hilbert space $H$, with inner product linear in the second entry. For a unit vector $x$ put $q_x=\langle x,Tx\rangle$ and $v_T(x)=\|Tx\|^2-|q_x|^2$. There is a unique $c_0\in\mathbb C$ minimizing $\|T-cI\|$. Writing $d=\|T-c_0 I\|$, one has

$$
 d^2=\sup_{\|x\|=1} v_T(x),\qquad \|T-cI\|^2\ge d^2+|c-c_0|^2\quad(c\in\mathbb C).
$$

Every sequence of unit vectors with $v_T(x_j)\to d^2$ has $q_{x_j}\to c_0$. A unit vector attains the supremum precisely when $q_x=c_0$ and $\|(T-c_0I)x\|=d$.

For the commutator map $D_T(X)=TX-XT$ on the bounded operators, let $P_x$ denote the orthogonal projection onto $\mathbb C x$ and $R_x=2P_x-I$. Then

$$
 \|D_T\|=\sup_{\|X\|\le1}\|TX-XT\|=\sup_{\|x\|=1}\|TR_x-R_xT\|=2d.
$$

These assertions do not assume $T$ is normal, compact, or norm attaining. The best scalar exists even when no unit vector attains the variance supremum and no reflection in a line attains the commutator supremum.

## Depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): every norm of an operator on the page, on $H$ or, for $D_T$, on $\mathcal B(H)$, is this operator norm.
- [Normalized variance of an observable](../../operator-theory/bounded-operators/robertson-schr-dinger-uncertainty-relation/variance.md): at a unit vector $x$ it agrees with $v_T(x)$ exactly when $\langle x,Tx\rangle$ is real, for example for self-adjoint $T$; for other $T$ the page means $v_T$ as defined in the statement.
- [Orthogonal projection onto the line of a unit vector](../../hilbert-spaces/hilbert-projection-theorem/orthogonal-projection-onto-a-unit-vector-line.md)

## Proof depends on

- [Existence of best approximations in finite-dimensional subspaces](exists-best-approximation-of-finite-dime.md)
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [Toeplitz–Hausdorff theorem](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/toeplitz-hausdorff.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Numerical range](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/numerical-range.md)
- [Norm of a multiplication operator on L²](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm.md)

## Related topics

- [Birkhoff–James orthogonality](../../banach-spaces/geometry-of-banach-spaces/birkhoff-james-orthogonality/birkhoff-james-orthogonal.md): being a best scalar shift says the centered operator is Birkhoff–James orthogonal to the identity; the variance formula also supplies unit-vector tests for this particular approximation problem.

## Expansion

A good expansion links:

- The identity $\|(T-cI)x\|^2=v_T(x)+|q_x-c|^2$ for unit $x$; no page yet.
- Finite-dimensional case: if $S$ is a linear map from a finite-dimensional subspace $F$ into $H$ with $\|S-tJ\|\ge\|S\|$ for all $t\in\mathbb C$, where $J$ is the inclusion, then some unit $z\in F$ has $\|Sz\|=\|S\|$ and $\langle z,Sz\rangle=0$; no page yet. Related: [Toeplitz–Hausdorff theorem](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/toeplitz-hausdorff.md) and [Birkhoff–James orthogonality](../../banach-spaces/geometry-of-banach-spaces/birkhoff-james-orthogonality/birkhoff-james-orthogonal.md).
- [Existence of best approximations in finite-dimensional subspaces](exists-best-approximation-of-finite-dime.md), for a best scalar on each finite-dimensional subspace.
- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md), to pass from finitely many unit vectors to all of them.
- The commutator map satisfies $\|D_T\|\le2\|T-cI\|$ for every scalar $c$, with reflections $R_x$ as unitary test operators; no page yet.
- [Norm of a multiplication operator on L²](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm.md), for the example where neither supremum is attained.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for the expectation and the mean-square deviation of an observable in a unit state; §2.2, (2.14), printed p. 66, for the operator norm.

- J. G. Stampfli, *The norm of a derivation*, Pacific Journal of Mathematics 33 (1970), 737–747: the corollary to Theorem 2 on p. 739 gives the unique best scalar and the quadratic lower bound away from it; Theorem 4 on p. 740 identifies the derivation norm with twice the distance to the scalars.

The variance formula, the sequence and attainment criteria, the supremum over reflections, and the nonattainment example are derived here.

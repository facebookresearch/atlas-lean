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

- [Squared deviation from a scalar at a unit vector is the vector variance plus the squared distance to the expectation](deviation-from-a-scalar-at-a-unit-vector.md)
- [If no scalar shift of the inclusion lowers the norm of a map from a nonzero finite-dimensional subspace, some norming unit vector is orthogonal to its image](norming-vector-orthogonal-to-its-image-in-finite-dimension.md)
- [The commutator map of an operator on a nonzero Hilbert space is bounded by twice its distance to each scalar, and reflections in lines are unitary test operators](commutator-norm-bounded-by-twice-the-scalar-distance.md)
- [Existence of best approximations in finite-dimensional subspaces](exists-best-approximation-of-finite-dime.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../Topology/metric-spaces/heine-borel.md)
- [Compactness by finite subcovers](../../../Topology/compactness/compact-subsets/finite-subcover.md)
- [Norm of a multiplication operator on L²](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm.md)

## Related topics

- [Birkhoff–James orthogonality](../../banach-spaces/geometry-of-banach-spaces/birkhoff-james-orthogonality/birkhoff-james-orthogonal.md): being a best scalar shift says the centered operator is Birkhoff–James orthogonal to the identity; the variance formula also supplies unit-vector tests for this particular approximation problem.

## Expansion

- Settle the three lemma pages linked first under `## Proof depends on`; they are own results whose derivations are given with the change that adds them.
- State on a page of its own the example, built from a multiplication operator on $L^2$ (see [Norm of a multiplication operator on L²](../../operator-theory/integral-and-multiplication/multiplication-operators-on-l/norm-lp-mul-clm.md)), in which no unit vector attains the variance supremum and no reflection in a line attains the commutator supremum.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for the expectation and the mean-square deviation of an observable in a unit state; §2.2, (2.14), printed p. 66, for the operator norm.

- J. G. Stampfli, *The norm of a derivation*, Pacific Journal of Mathematics 33 (1970), 737–747: the corollary to Theorem 2 on p. 739 gives the unique best scalar and the quadratic lower bound away from it; Theorem 4 on p. 740 identifies the derivation norm with twice the distance to the scalars.

The variance formula, the sequence and attainment criteria, the supremum over reflections, and the nonattainment example are derived here.

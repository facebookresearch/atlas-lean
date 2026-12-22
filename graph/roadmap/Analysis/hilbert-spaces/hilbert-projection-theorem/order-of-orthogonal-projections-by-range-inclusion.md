# The order of orthogonal projections is inclusion of their ranges

Let $P,Q$ be orthogonal projections on a complex Hilbert space $H$. Write $P\le Q$ when $\langle x,Px\rangle\le\langle x,Qx\rangle$ for every $x\in H$. Then

$$
P\le Q\quad\Longleftrightarrow\quad \operatorname{ran}P\subseteq\operatorname{ran}Q.
$$

Under these equivalent conditions $QP=PQ=P$, and $Q-P$ is an orthogonal projection.

## Depends on

- [Orthogonal projection](../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md): each operator is self-adjoint and idempotent; in particular $\langle x,Px\rangle=\|Px\|^2$, and likewise for $Q$.
- [Positive operator on a real or complex inner product space](../../operator-theory/bounded-operators/positive-operator-hilbert.md): the order in the statement means that the quadratic form of the self-adjoint difference $Q-P$ is nonnegative.

## Proof depends on

- [Closed subspaces as ranges of orthogonal projections](closed-subspaces-and-ranges-of-orthogonal-projections.md): if $P\le Q$ and $y\in\operatorname{ran}P$, then $Py=y$, so $\|y\|^2\le\|Qy\|^2$. Orthogonally decomposing $y=Qy+(I-Q)y$ shows that $\|(I-Q)y\|^2=0$. Thus $y=Qy\in\operatorname{ran}Q$. Conversely, under range inclusion $Q$ fixes every $Px$, so $QP=P$. Taking adjoints gives $PQ=P$ as well.
- [Projection onto the complementary orthogonal summand](projection-onto-the-complementary-summand.md): under the inclusion, $Qx=PQx+(I-P)Qx$ is an orthogonal decomposition whose first term is $Px$. Hence $\|Qx\|^2-\|Px\|^2=\|(I-P)Qx\|^2\ge0$, giving $P\le Q$. The difference is self-adjoint and $(Q-P)^2=Q-QP-PQ+P=Q-P$, so it too is an orthogonal projection.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=63), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.3. Characterizing the order by range inclusion and proving the commutation and projection consequences is posed as an exercise in Problem 1.7, printed p. 51. Theorem 1.7 on printed p. 49 supplies the orthogonal decomposition.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842, for the equivalence: for symmetric idempotent linear maps on a real or complex inner product space, $p\le q$ in the order where $q-p$ is positive exactly when the range of $p$ lies in the range of $q$, `LinearMap.IsSymmetricProjection.le_iff_range_le_range` and `LinearMap.le_def`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Positive.lean#L236-L237 and https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Positive.lean#L181; for $QP=P$ under range inclusion, `LinearMap.IsIdempotentElem.comp_eq_right_iff`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Projection.lean#L680-L682; for $Q-P$ being a symmetric idempotent under range inclusion, `LinearMap.IsSymmetricProjection.sub_of_range_le_range`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Symmetric.lean#L358-L360; for $QP=PQ=P$ and the commutation in the operator form, `IsStarProjection.le_tfae` and `IsStarProjection.commute_of_le`, https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Projection.lean#L90-L96 and https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/CStarAlgebra/Projection.lean#L121-L122.

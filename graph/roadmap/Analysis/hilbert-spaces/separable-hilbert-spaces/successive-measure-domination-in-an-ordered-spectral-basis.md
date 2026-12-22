# Successive measure domination in an ordered spectral basis

Let $A$ be self-adjoint on a separable complex Hilbert space $H$, with spectral projections $P_A(E)$ and scalar measures $\mu_v(E)=\langle v,P_A(E)v\rangle$ on Borel sets $E\subseteq\mathbb R$. Write $H_v$ for the closed linear span of $f(A)v$ over all bounded Borel functions $f$.

There is an ordered spectral basis: unit vectors $v_j$, indexed either by $j=1,\ldots,N$ for some $N\ge0$ or by all positive integers $j$ (the empty sequence, $N=0$, exactly when $H=\{0\}$), whose cyclic subspaces $H_{v_j}$ are mutually orthogonal and have Hilbert sum $H$, such that at each index $j$,

$$w\in\left(\bigoplus_{i<j} H_{v_i}\right)^\perp\quad\Longrightarrow\quad \mu_w\ll\mu_{v_j}.$$

In particular $\mu_{v_{j+1}}\ll\mu_{v_j}$ whenever a next vector is present. Domination means absolute continuity, not a pointwise inequality of masses. The spanning objects are the cyclic subspaces, not necessarily the individual vectors.

## Depends on

- [Spectral basis of a projection-valued measure](../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/spectral-basis-size-in-two-dimensions/spectral-basis.md)
- [Maximal spectral vectors and measures](../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/maximal-spectral-vectors.md)
- [Orthogonal complement in a Hilbert space](../hilbert-projection-theorem/orthogonal-complement.md)
- [Borel σ-algebra](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): the self-adjoint operator need not be bounded.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the separability assumption is on the ambient Hilbert space.
- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): use the real spectral projections of the given operator.
- [Finite complex coefficient measure of a PVM](../../operator-theory/spectral-theory/spectral-measures-and-integrals/scalar-measure/scalar-measure.md): the diagonal coefficient measure is a positive measure, with total mass the squared norm of the vector.
- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): use the bounded Borel calculus to define the cyclic subspace.
- [Absolute continuity of a vector measure with respect to another](../../../MeasureTheory/signed-vector-measures/absolute-continuity-and-decomposition-of-vector/absolute-continuity-of-measures/absolutely-continuous.md): here the measures are finite positive scalar measures associated to vectors. For every Borel $E$, $\mu_{v_j}(E)=0$ implies $\mu_w(E)=0$ for every $w$ in the indicated orthogonal complement.

## Proof depends on

- [Existence of a maximal spectral vector](../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/existence-of-a-maximal-spectral-vector.md)
- [An orthonormal family in a separable space is countable](countable-of-orthonormal.md): unit vectors from mutually orthogonal cyclic subspaces form an orthonormal family. Separability therefore bounds the number of terms; countability alone does not prove exhaustion.

## Expansion

Attach reduction of the orthogonal remainder by the spectral projections (Lemma 3.3, pp. 105–106), the maximal-vector construction on each nonzero remainder (Lemma 3.15, pp. 117–118), and a choice of these vectors that exhausts $H$ as required in Theorem 3.16 (compare the total-set construction of Lemma 3.4, p. 106).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=130), 2nd ed., AMS Graduate Studies in Mathematics 157, §3.3, maximal spectral vector and Lemma 3.15, pp. 117–118; ordered spectral basis, Theorem 3.16 and its immediately following absolute-continuity observation, p. 118. For the meaning of a spectral basis see Lemma 3.4, (3.39)–(3.41), p. 106. The existence result is stated by analogy with that construction; there is no separate detailed proof on p. 118. The Hilbert space convention used here is specified in §1.2, p. 48.

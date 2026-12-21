# Reconstruction of a closed operator from its blocks

Let $A$ be a closed operator on $H=\bigoplus_j H_j$, a countable orthogonal decomposition of a separable complex Hilbert space. Suppose the projections $P_j$ preserve $D(A)$ and commute with $A$ there. Write $A_j$ for the restriction of $A$ to $D(A)\cap H_j$, acting in $H_j$. Then every $A_j$ is closed, and

$$A=\bigoplus_j A_j.$$

In particular, a vector $(u_j)_j\in H$ belongs to $D(A)$ exactly when $u_j\in D(A_j)$ for every $j$ and $\sum_j\|A_j u_j\|^2<\infty$.

## Depends on

- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Domain of a countable orthogonal sum of operators](domain-of-a-countable-orthogonal-sum-of-operators.md)
- [Closedness of a partial linear map](../closed-partial-linear-map.md)
- [Orthogonal projection](../../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)

## Proof depends on

- [Restriction to reducing summands](restriction-to-reducing-summands.md): the reverse inclusion uses the finite truncations of a vector in the sum domain: both those truncations and their images converge, so the limiting pair belongs to the closed graph.
- [Orthogonal vectors summing to a unit vector](../../../../hilbert-spaces/vector-identities-and-inequalities/pythagoras-for-finitely-many-pairwise-orthogonal/sum-norm-sq-eq-one-of-norm-sum-eq-one.md): the squared tail norms of the vector and its image are the sums of the corresponding squared component norms.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=102), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.5, Lemma 2.25, closed case and finite partial-sum argument following (2.101), p. 90; domain (2.98), p. 89.

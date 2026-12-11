# Restriction to reducing summands

Suppose $H=\bigoplus_j H_j$ is an orthogonal decomposition of a separable complex Hilbert space and $A:D(A)\subseteq H\to H$ is a densely defined linear operator. Let $P_j$ be the orthogonal projection onto $H_j$. Assume $P_j D(A)\subseteq D(A)$ and $AP_j u=P_j Au$ for every $u\in D(A)$ and every $j$; this is the reducing hypothesis.

The restriction $A_j$ with domain $P_jD(A)=D(A)\cap H_j$ and action $A_jv=Av$ takes values in $H_j$. Then

$$A\subseteq\bigoplus_j A_j.$$

This is graph inclusion: each $u\in D(A)$ lies in the domain of the sum and the two operators agree at $u$. It does not, on its own, give the reverse domain inclusion.

## Depends on

- [Domain of a countable orthogonal sum of operators](domain-of-a-countable-orthogonal-sum-of-operators.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Orthogonal projection](../../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)

## Proof depends on

- [A complete subspace has an orthogonal projection](../../../../hilbert-spaces/of-complete-space.md)
- [Orthogonal vectors summing to a unit vector](../../../../hilbert-spaces/pythagoras-for-finitely-many-pairwise-orthogonal/sum-norm-sq-eq-one-of-norm-sum-eq-one.md): apply finite Pythagoras to the orthogonal components of $Au$, normalizing a nonzero partial sum first.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=102), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.5, definition preceding Lemma 2.25, Lemma 2.25, (2.101) and the first paragraph of its proof, p. 90.

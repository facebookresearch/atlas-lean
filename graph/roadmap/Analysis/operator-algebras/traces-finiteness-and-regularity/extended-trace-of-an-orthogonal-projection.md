# The extended Hilbert-space trace of an orthogonal projection

Let $P$ be an orthogonal projection on a separable complex Hilbert space $H$. For any orthonormal basis $(e_j)$ of $H$, the canonical Hilbert-space trace satisfies

$$\operatorname{tr}(P)=\sum_j\langle e_j,Pe_j\rangle=\dim(\operatorname{ran}P).$$

The series has nonnegative terms. Its value is the rank when the range is finite dimensional, including the value zero for the zero projection, and is $+\infty$ when the range is infinite dimensional. Thus the convention for infinite trace does not depend on the choice of basis.

## Depends on

- [Orthogonal projection](../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md): $P^2=P=P^*$ on $H$.
- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): the Hilbert norm topology is separable.
- [Trace-class operators on an arbitrary Hilbert space](../../operator-theory/spectral-theory/trace-class-operators.md): the ordinary diagonal sum for a positive operator is allowed to be infinite; here $|P|=P$ since $P$ is positive and $P^2=P^*P$.

## Proof depends on

- [Closed subspaces as ranges of orthogonal projections](../../hilbert-spaces/orthogonality-and-projections/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): the range $M$ is closed and $e_j-Pe_j\in M^\perp$. In particular $\langle e_j,Pe_j\rangle=\|Pe_j\|^2$. The range basis used below is countable: projecting a countable dense set of $H$ gives a countable dense set of $M$.
- [A separable Hilbert space admits a countable Hilbert basis](../../hilbert-spaces/orthonormal-bases/separable-hilbert-spaces/exists-countable-hilbert-basis.md): choose an orthonormal basis $(v_k)$ for $M$. For any Hilbert basis $(d_l)$, finite sums $\sum_{l\in I}d_l\langle d_l,v\rangle$ are the closest vectors to $v$ in their finite spans, by orthogonality of the residual. Density of the full span makes the residual norms tend to zero over increasing exhaustive finite sets. Pythagoras therefore gives $\sum_l|\langle d_l,v\rangle|^2=\|v\|^2$. Apply this first in $M$ to $Pe_j$: its coefficient at $v_k$ is $\langle v_k,e_j\rangle$. After summing in $j$, interchange the two nonnegative sums (each is the supremum over finite rectangular subsums). Applying the same identity in $H$ to each unit $v_k$ gives $\sum_j|\langle v_k,e_j\rangle|^2=1$. The diagonal sum is consequently $\sum_k1$, as claimed.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181), AMS Graduate Studies in Mathematics 157 (2014). The identity, including the infinite-trace convention, is posed as an exercise in §6.3, Problem 6.10, printed p. 169. See (6.28), p. 167, and the positive-operator test in Problem 6.9, p. 169; the basis identity is §1.2, Theorem 1.3(iii), (1.22), p. 47, with the separability convention on p. 48.

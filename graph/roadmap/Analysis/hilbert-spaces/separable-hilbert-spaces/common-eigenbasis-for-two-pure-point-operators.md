# A common eigenbasis for two self-adjoint operators of pure point type

Let $A$ and $B$ be self-adjoint operators on a separable complex Hilbert space $H$, each of pure point type: its scalar spectral measures are purely atomic. Write $P_A$ and $P_B$ for their spectral measures. The following conditions are equivalent:

1. $A$ and $B$ strongly commute: $P_A(E)P_B(F)=P_B(F)P_A(E)$ for all Borel sets $E,F\subseteq\mathbb R$.
2. $H$ has an orthonormal basis consisting of vectors in $D(A)\cap D(B)$ that are eigenvectors of both operators.

Neither boundedness of the operators nor finite multiplicity of the eigenvalues is assumed.

## Depends on

- [Separable space](../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md): separability is for the norm topology of $H$.
- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md): for either operator write $P$ for its projection-valued measure and $\mu_v(E)=\langle v,P(E)v\rangle=\|P(E)v\|^2$. Pure atomicity means each $\mu_v$ is carried by a countable set.
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): self-adjointness and the domains $D(A)$, $D(B)$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the spectral measures $P_A$ and $P_B$ of the two self-adjoint operators.
- [Absolutely continuous, singular continuous and pure point spectral subspaces](../../operator-theory/spectral-theory/spectrum-of-self-adjoint-operators/spectral-subspaces-of-the-three-measure-types.md): the pure point subspace $H_{\mathrm{pp}}$; pure point type means $H_{\mathrm{pp}}=H$.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): for a self-adjoint $T$ with spectral measure $P$, the range of $P(\{a\})$ is exactly $\ker(T-aI)$. Indeed the spectral integral gives $\|(T-aI)v\|^2=\int|t-a|^2\,d\mu_v(t)$ on $D(T)$ (first for bounded truncations, then by their norm limit). A vector supported spectrally at $a$ belongs to $D(T)$ since its second moment is finite, and the displayed norm vanishes; conversely an eigenvector has no mass off $a$. For a pure point operator, strong countable additivity therefore writes each vector as the norm sum of its singleton components.
- [A separable Hilbert space admits a countable Hilbert basis](exists-countable-hilbert-basis.md): assume strong commutation. The product $P_A(\{a\})P_B(\{b\})$ is the orthogonal projection onto the intersection of the two eigenspaces: commuting orthogonal projections have a self-adjoint idempotent product, and that product fixes exactly their common range. Different pairs give orthogonal intersections. Their closed span is all of $H$: decompose any vector first into its $A$ components and then each such component into its $B$ components, which stay in the original $A$ eigenspace by commutation. Each joint range is a separable Hilbert space (project a countable dense set onto it). Taking an orthonormal basis in each nonzero joint range gives the required basis. Conversely, on a joint eigenvector with eigenvalues $a,b$, the two spectral projections act by $1_E(a)$ and $1_F(b)$. They commute there, hence on the dense span and, by boundedness, on all of $H$.

## Related topics

- [Simultaneous diagonalization theorem](../../../QuantumInformation/not-yet-classified/part-01/commute-iff-exists-orthonormal-basis-for.md): finite-dimensional variant for two symmetric linear maps, with ordinary commutation.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=150), AMS Graduate Studies in Mathematics 157 (2014), §4.2, Problem 4.5, printed p. 138. The equivalence is posed as an exercise in Problem 4.5; (4.26)–(4.28), pp. 137–138, explain commutation in terms of bounded spectral functions. Pure point type refers to (3.86), p. 118.

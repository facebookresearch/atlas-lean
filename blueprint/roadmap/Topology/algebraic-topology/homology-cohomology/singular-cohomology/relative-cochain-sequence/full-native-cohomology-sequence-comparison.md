# The cohomology long exact sequence in the native cochain model

For a subspace $A\subset X$ and an abelian group $G$, there is a natural
long exact sequence

$$
\cdots\longrightarrow H^n(X,A;G)\xrightarrow{j^*}H^n(X;G)
\xrightarrow{i^*} H^n(A;G)\xrightarrow{\delta}H^{n+1}(X,A;G)
\longrightarrow\cdots,
$$

starting with $0\longrightarrow H^0(X,A;G)$. The map $j^*$ is induced by
including relative cochains, and $i^*$ by restricting cochains to $A$. To compute $\delta$ on an $n$-cocycle of $A$, extend
it to a cochain of $X$, then take the class of its coboundary in
$H^{n+1}(X,A;G)$. The indexed native cochain sequence $E(P,G)$ is canonically naturally identified with this sequence, with all maps and the initial degree-zero term in the stated conventions.

## Proof sketch

The positive cochain and relative kernel dictionaries identify the objects and maps. The native six-term exactness theorem and the three reverse class chases give exactness at every positive indexed term; degree-zero injectivity supplies the actual initial zero term. The shared object comparisons make overlapping segments agree, assembling into the explicit E complex. Pair and coefficient naturality give the full natural comparison. The empty pair reduction matches the absolute convention; no statement about the homology of the original chain complex is substituted for this cohomological construction.

## Depends on

- [The cochain complex encoding the full cohomology sequence](full-cohomology-sequence-complex.md)
- [The native six-term cohomology segment in classical coordinates](native-six-term-cohomology-segment-comparison.md)
- [Injectivity at the start of the cohomology sequence](relative-degree-zero-cohomology-inclusion-injective.md)
- [Contravariant pair naturality of the cohomology boundary](cohomology-boundary-pair-naturality.md)
- [Coefficient naturality of the cohomology boundary](cohomology-boundary-coefficient-naturality.md)
- [The empty-pair cohomology reduction](empty-pair-cohomology-sequence-reduction.md)
- [Exact pair of maps and exact sequences of groups](../../../../../Algebra/modules/exact-sequence-groups.md)

## Proof depends on

- [Relative classes killed in absolute cohomology come from the boundary](relative-cohomology-kernel-inclusion-lift.md)
- [Classes killed by restriction come from relative cohomology](absolute-cohomology-kernel-restriction-lift.md)
- [Classes killed by the boundary extend as ambient cocycles](subspace-cohomology-kernel-boundary-lift.md)
- [Exactness of the six-term segments of the long exact homology sequence](../../../../../CategoryTheory/homological-algebra/complexes-and-homology/long-exact-homology-sequence.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press (2002) — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Section3.1 pp.197–200, full singular cochain definition, degree-zero computation, relative kernel/extension construction, and extension-coboundary connecting formula; exactness chases use Theorem2.16 pp.116–117 with cochain shape.
- [Native source and compiled-signature inventory](../../../../../../sources/relative-cochain-sequence.json).

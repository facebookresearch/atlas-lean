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

## Idea

Restriction is onto degreewise because a cochain extends by zero. The coboundary of an extended cocycle is relative, giving the positive connecting class. The native cochain models retain these maps and their two naturality directions.

## Statements

- [The cohomology long exact sequence in the native cochain model](full-native-cohomology-sequence-comparison.md)
- [The native contravariant pair cochain family](native-pair-hom-cochain-family.md)
- [Degreewise splitting of the native integral subspace inclusion](native-pair-inclusion-degreewise-split.md)
- [The native short exact cochain sequence of a pair](native-relative-cochain-short-exact.md)
- [Extension by zero as a degreewise section of restriction](extension-by-zero-cochain-section.md)
- [The native cochain short exact sequence in kernel coordinates](relative-cochain-short-exact-kernel-comparison.md)
- [The coboundary of an extended subspace cocycle is relative](extended-cocycle-coboundary-is-relative.md)
- [The relative preimage of an extended coboundary is a cocycle](extended-coboundary-relative-cocycle.md)
- [Independence from the choice of cocycle extension](cohomology-connecting-extension-independence.md)
- [Independence from the subspace cocycle representative](cohomology-connecting-representative-independence.md)
- [The extension-coboundary connecting homomorphism](cohomology-connecting-class-homomorphism.md)
- [The positive native cohomological connecting formula](native-cohomology-boundary-positive-formula.md)
- [Relative classes killed in absolute cohomology come from the boundary](relative-cohomology-kernel-inclusion-lift.md)
- [Classes killed by restriction come from relative cohomology](absolute-cohomology-kernel-restriction-lift.md)
- [Classes killed by the boundary extend as ambient cocycles](subspace-cohomology-kernel-boundary-lift.md)
- [Injectivity at the start of the cohomology sequence](relative-degree-zero-cohomology-inclusion-injective.md)
- [Contravariant pair naturality of the cohomology boundary](cohomology-boundary-pair-naturality.md)
- [Coefficient naturality of the cohomology boundary](cohomology-boundary-coefficient-naturality.md)
- [The empty-pair cohomology reduction](empty-pair-cohomology-sequence-reduction.md)
- [The native six-term cohomology segment in classical coordinates](native-six-term-cohomology-segment-comparison.md)
- [The cochain complex encoding the full cohomology sequence](full-cohomology-sequence-complex.md)

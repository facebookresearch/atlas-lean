# Reconstructing an extension from its Busby homomorphism

Let $A,B$ be possibly nonunital complex C-star algebras. Write
$M(B)$ for the multiplier algebra, $Q(B)=M(B)/B$, and
$q_B:M(B)\to Q(B)$ for its quotient map. For a nonunital star
homomorphism $\tau:A\to Q(B)$, form the closed pullback

$$
 E_\tau=\{(m,a)\in M(B)\times A:q_B(m)=\tau(a)\}.
$$

The norm and star operation are inherited from the product. The maps
$b\mapsto(\iota_B(b),0)$ and $(m,a)\mapsto a$ give the exact sequence

$$
 0\longrightarrow B\longrightarrow E_\tau\longrightarrow A\longrightarrow0.
$$

For any exact C-star extension $0\to B\xrightarrow j E\xrightarrow p A\to0$,
its action on the ideal defines $\lambda_E:E\to M(B)$: the multiplier
acts on $B$ by the left and right products in $E$, transported through
$j$. Its Busby homomorphism is the unique map $\tau_E:A\to Q(B)$ with
$q_B\lambda_E=\tau_Ep$.

The canonical map

$$
 E\longrightarrow E_{\tau_E},
 \qquad e\longmapsto(\lambda_E(e),p(e))
$$

is a star isomorphism commuting with the inclusion of $B$ and the
quotient to $A$. Conversely, the Busby homomorphism of $E_\tau$ is
$\tau$.

Thus Busby homomorphisms correspond to strong isomorphism classes of exact
extensions with fixed ideal and quotient identifications. Here a strong
isomorphism is an isomorphism of middle algebras inducing the identity on
both $A$ and $B$. It is distinct from conjugating a Busby homomorphism
by a multiplier unitary.

No essential-ideal, separability, stability, unitality, or nonzero-algebra
hypothesis is needed. The construction includes the zero Busby map and the
zero ideal.

## Depends on

- [Exact C-star extension data](../extensions-of-c-algebras-and-busby-invariants/concrete-extensions-of-c-star-algebras/cstar-extension.md).
- [Outer multiplier algebra](../../c-star-algebra-constructions/multiplier-algebras/outer/outer-multiplier.md).
- [Outer quotient map](../../c-star-algebra-constructions/multiplier-algebras/outer/outer-quotient-map.md).
- [Busby homomorphism](../extensions-of-c-algebras-and-busby-invariants/busby-defs/busby-hom.md).
- [Closed C-star pullback](../../c-star-algebra-constructions/pullbacks-and-direct-sums-of-c-algebras/pullbacks-of-complex-nonunital-c-star-algebras/pullback-2.md).
- [Equivalences of C-star extensions](../extensions-of-c-algebras-and-busby-invariants/concrete-extensions-of-c-star-algebras/equiv.md).
- [Strong equivalences of C-star extensions](../extensions-of-c-algebras-and-busby-invariants/concrete-extensions-of-c-star-algebras/is-strong.md).
- [Ambient-algebra multiplier action](../../c-star-algebra-constructions/multiplier-algebras/outer/multiplier-extension.md).

## Proof depends on

- [Exactness of its two maps](../extensions-of-c-algebras-and-busby-invariants/concrete-extensions-of-c-star-algebras/exact.md).
- [Universal pullback lift](../../c-star-algebra-constructions/pullbacks-and-direct-sums-of-c-algebras/pullbacks-of-complex-nonunital-c-star-algebras/lift.md).
- [Exact extension from an exact pair](../extensions-of-c-algebras-and-busby-invariants/concrete-extensions-of-c-star-algebras/of-exact.md).
- [Uniqueness of the ambient multiplier extension](../../c-star-algebra-constructions/multiplier-algebras/outer/multiplier-extension-unique.md).

## Sources

- Bruce Blackadar, *K-Theory for Operator Algebras*.

Edition, passage and scope details are recorded in the
[source inventory](../../../../../sources/functional-analysis-operator-k-foundations.md#busby-scope).

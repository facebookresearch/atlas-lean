# Reflexivity of a complex Banach space and its realification

A complex Banach space is reflexive if and only if its underlying real Banach space is reflexive.

## Proof outline

Let \(R(f)=\operatorname{Re}f\) be the real-linear isometric bijection \(E^*_{\mathbb C}\to(E_{\mathbb R})^*\). Apply the same identification to the complex dual and transport via \(R\). This gives a real-linear bijection of biduals \(T(F)(g)=\operatorname{Re}F(R^{-1}g)\). For each \(x\in E\), \(T(J_{\mathbb C}(x))(g)=g(x)=J_{\mathbb R}(x)(g)\). Thus one canonical evaluation map is onto exactly when the other is.

## Depends on

- [The canonical bidual map](../../../../../duality-and-weak-topologies/james-compactness-support/duality/canonical-bidual-map.md)
- [Continuous dual of a topological module](../../../../../../../Topology/topological-modules/dual-space.md)

## Proof depends on

- [Real continuous functionals extend to scalar-linear functionals](../../../../../duality-and-weak-topologies/james-compactness-support/duality/real-dual-extension.md)

## Sources

- M. Fabian, P. Habala, P. Hájek, V. Montesinos and V. Zizler, *Banach Space Theory*, Springer, 2011, [Chapter 2](https://link.springer.com/chapter/10.1007/978-1-4419-7515-7_2), §2.1, p. 55: the real-part identification and its inverse.
- W. Rudin, *Functional Analysis*, 2nd ed., McGraw–Hill, 1991, §4.5, p. 95, equation (1) and the paragraphs after it, for the evaluation embedding and the criterion for reflexivity.

# Generic-fibre restriction of cubist line bundles over a discrete valuation ring

Let $R$ be a discrete valuation ring with fraction field $K$, and let $G$ be a smooth commutative
group scheme of finite type over $R$, not necessarily separated. Write $G_K$ for its generic fibre.

A cubist structure on a line bundle $L$ on $G$ is a nowhere vanishing section $\tau_L$ of its
[cube bundle](../pazuki-comparison/cube-bundle-of-a-line-bundle.md) $C_3(L)$ on $G^3$ that is
invariant under permutations of the three factors and satisfies

$$\tau_L(x+y,z,t) \otimes \tau_L(x,y,t) = \tau_L(x,y+z,t) \otimes \tau_L(y,z,t)$$

for all $x,y,z,t \in G(T)$ and every $R$-scheme $T$. The equality uses the canonical identification
of the tensor products given by cancelling dual factors. An isomorphism $u \colon L \to M$ is
cubist if the induced isomorphism $C_3(u)$ takes $\tau_L$ to $\tau_M$.

For any two cubist line bundles $L,M$ on $G$, every cubist isomorphism $L|_{G_K} \to M|_{G_K}$
extends to a unique cubist isomorphism $L \to M$ on $G$.

## Expansion

State and link the description of vertical divisors by orders on the components of the special
fibre, the finite étale group of components and the relation on those orders imposed by the cube
trivialization (Moret-Bailly, II, §1.1.2).

## Depends on

- [Discrete valuation rings](../../../../RingTheory/valuation-rings/discrete-valuation-rings/discrete-valuation-ring.md)
- [Smooth morphisms of schemes](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Line bundles](../../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [The cube bundle of a line bundle](../pazuki-comparison/cube-bundle-of-a-line-bundle.md)

## Proof depends on

- [Flatness of smooth algebras](../../../../RingTheory/algebras-and-differentials/smooth-and-formally-smooth-algebras/smooth-algebras-are-flat/flatness-of-the-underlying-module.md)
- [Scheme-theoretic density of the generic fibre over a discrete valuation ring](../../../schemes-and-morphisms/flat-morphisms-and-descent/scheme-theoretic-dominance/is-open-immersion-and-is-scheme-theoreti.md)
- [Stalks of smooth schemes over a regular ring are regular](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md)
- [A regular local ring is a unique factorization domain](../../../../RingTheory/local-rings/regular-local-rings/regular-local-ufd.md)
- [Connected and irreducible components of a smooth scheme over a field](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/connected-component-eq-irreducible-compo-2.md)
- [Discrete valuation rings at generic points of the special fibre](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-discrete-valuation-ring-stalk-of-smoo-2.md)
- [The base uniformizer generates the maximal ideal at those points](../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/maximal-ideal-stalk-eq-span-of-smooth-of.md)
- [Pointed maps on a compact group](../../../../MeasureTheory/haar-measure/integration-against-invariant-measures/eq-zero-of-diff-eq-zero.md),
  for the orders viewed as real numbers on the finite group of geometric components

## Sources

- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <https://numdam.org/item/AST_1985__129__1_0.pdf>: I, (2.4.1)–(2.4.4) and Definition 2.4.5,
  pp. 18–19; II, §0, p. 39 (line bundles and $\mathbb{G}_m$-torsors), §1.0 and Theorem 1.1 (i),
  p. 40, with the proof in §1.1.2, pp. 41–42.

# Geometric morphism

Let $\mathcal E$ and $\mathcal S$ be elementary toposes. A **geometric morphism**
$p:\mathcal E\to\mathcal S$ consists of functors $p^*:\mathcal S\to\mathcal E$ and
$p_*:\mathcal E\to\mathcal S$, an adjunction $p^*\dashv p_*$, and preservation of finite
limits by $p^*$. The functors are called inverse image and direct image, respectively.

Preservation includes the terminal object, not just binary products. The adjunction includes its
unit, counit and triangle identities. No additional left adjoint to $p^*$, right adjoint to $p_*$,
connectedness or Grothendieck hypothesis is part of the definition.

## Depends on

- [Elementary topos](../../elementary-toposes/is-topos.md)
- [Adjunction](../../../adjunctions-and-kan-extensions/adjunction.md)
- [Functor preserving finite limits](../../../limits-and-colimits/preservation-and-creation/finite-limit-preserving-functor.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §VII.1,
  Definition 1 (p. 348).
- P. T. Johnstone, *Sketches of an Elephant*, vol. 1, Oxford University Press, 2002,
  Definition A4.1.1(a).

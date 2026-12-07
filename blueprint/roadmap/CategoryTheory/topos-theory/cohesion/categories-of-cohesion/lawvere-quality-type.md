# Lawvere's functor-level quality type

Let $\mathcal F,\mathcal S$ be extensive categories. A functor
$q^*:\mathcal S\to\mathcal F$ makes $\mathcal F$ a **quality type over $\mathcal S$**
if $q^*$ is full and faithful and there is a single functor
$q:\mathcal F\to\mathcal S$ with adjunctions

$$
q\dashv q^*\dashv q.
$$

Thus the same functor is a reflector and a coreflector of the fully faithful $q^*$.
No cartesian closure, topos or pre-cohesive structure is assumed by this definition.

## Depends on

- [Fully faithful functor](../../../categories-and-functors/fully-faithful-functor.md)
- [Adjoint triple](../../../adjunctions-and-kan-extensions/adjoint-triple.md)
- [Finitary extensive category](../../../regular-and-extensive-categories/finitary-extensive-category.md)

## Proof depends on

## Sources

- F. W. Lawvere, *Axiomatic cohesion*, TAC 19 (2007), 41–49,
  Definition 1, p. 43. [Paper](https://tac.mta.ca/tac/volumes/19/3/19-03.pdf).

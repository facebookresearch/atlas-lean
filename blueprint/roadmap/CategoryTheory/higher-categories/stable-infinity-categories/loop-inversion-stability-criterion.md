# Loop inversion implies stability

Let $A$ be a pointed infinity-category with finite limits, and let
$\Omega a=0\times_a0$ be its loop functor. If $\Omega:A\to A$ is an equivalence, then
$A$ is stable.

## Proof sketch

Finite limits supply fibers. Apply the dual of the proof that a pointed category with
cofibers and invertible suspension is stable. Transport the comma-category lifting
tests along the loop equivalence; the pointed fiber diagrams and pasting argument show
that fiber sequences are also cofiber sequences. The inverse of the loop functor and
pullback cancellation then construct cofibers for arbitrary arrows and identify the
fiber and cofiber sequences. This is the independent pointed-category argument in the
source theorem.

## Depends on

- [Limits in infinity-categories](../infinity-category-theory/limits-and-kan-extensions/infinity-limit.md)
- [Zero objects in infinity-categories](../../../Topology/not-yet-classified/stable-infinity-mapping-spaces/is-zero-object.md)

## Proof depends on

- [Infinity-categories of cones and cocones](../infinity-category-theory/functors-and-equivalences/functors-and-adjunctions/cone-infinity-category.md)
- [Pointwise functor limits and colimits](../infinity-category-theory/limits-and-kan-extensions/pointwise-functor-colimits.md)

## Sources

- Emily Riehl and Dominic Verity, Elements of Infinity-Category Theory, Cambridge University Press, 2022 — [checked edition](https://emilyriehl.github.io/files/elements.pdf), Theorem 4.4.12(v), pp. 125–130, dual to the complete proof of (iv)⇒(i); Definition 4.4.3, Theorem 3.5.3, Propositions 3.4.5, 3.4.11, 4.2.7 and 4.3.11.

## Expansion

1. Construct the pointed fiber and cofiber functors and the loop/suspension diagrams of Elements Definition 4.4.3.
2. Supply the comma-category equivalence transport and absolute lifting tests of Propositions 3.4.5 and 3.4.11 and Theorem 3.5.3.
3. Supply the join/comma comparison and pullback/pushout pasting and cancellation of Propositions 4.2.7 and 4.3.11, including the coherent prism argument used in Theorem 4.4.12.

The spectral Yoneda construction for a category already known to be stable does not establish this criterion. These independent pointed-category proof supports remain required.

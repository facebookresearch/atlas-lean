# Transporting marked lifts across a reduction square

Let $u:\mathcal C\to\mathcal C_0$ and $v:\mathcal D\to\mathcal D_0$ be functors of small groupoids. Let $F:\mathcal C\to\mathcal D$ and $F_0:\mathcal C_0\to\mathcal D_0$ be fully faithful, with $F$ essentially surjective, and let $\theta:vF\xrightarrow{\sim}F_0u$ be a natural isomorphism. Fix $P_0\in\mathcal C_0$. A marking of $P$ is an isomorphism $a:uP\xrightarrow{\sim}P_0$; arrows of marked objects commute with the markings after reduction.

The assignment

$$(P,a)\longmapsto(FP,F_0(a)\circ\theta_P)$$

induces a bijection on isomorphism classes of marked objects over $P_0$ and $F_0P_0$ respectively.

## Depends on

- [Groupoid](../../../CategoryTheory/examples-of-categories/groupoids-and-connected-categories/groupoid.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)
- [Natural transformation](../../../CategoryTheory/categories-and-functors/natural-transformation.md)

## Proof depends on

- Full faithfulness here means bijectivity on each set of arrows. Essential surjectivity means every target object is isomorphic to an image, as in the [criterion for an equivalence](../../../CategoryTheory/categories-and-functors/isomorphisms-equivalences-and-transport/functor-as-equivalence.md).

## Expansion

Check the direction of the reduction comparison in the display application. Lift a target object up to isomorphism, then pull its marking back using fullness below. Lift an isomorphism of two marked images using fullness above; naturality of $\theta$ and faithfulness below force the marking identity.

## Sources

- T. Zink, *Lectures on p-Divisible Group*, for the marked deformation problem.

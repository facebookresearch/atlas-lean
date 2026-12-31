# Recovering the top derivative in the bounded-iterate conjugacy criterion

Let $r\ge 1$ be real and $f$ an orientation-preserving $C^r$ diffeomorphism of
$\mathbb T=\mathbb R/\mathbb Z$. For a strictly increasing lift $F$ with $F(x+1)=F(x)+1$,
the rotation number of $f$ is the class of $\lim_{n\to\infty}F^n(0)/n$ modulo $\mathbb Z$.
Suppose it has a representative $\alpha\notin\mathbb Q$, and put $R_\alpha(x)=x+\alpha$ on
$\mathbb T$.

Write $r=k+\theta$ with $k\ge 1$ an integer and $0\le\theta<1$. For $\theta=0$, $C^r$ means
$k$ continuous derivatives. For $\theta>0$ it also requires the $k$th derivative to be
$\theta$-Hölder. For a diffeomorphism these conditions apply to a lift and its inverse.

**Herman's bounded-iterates criterion.** The following are equivalent:

1. There exists an orientation-preserving $C^r$ diffeomorphism $h$ of $\mathbb T$ with
   $h\circ f=R_\alpha\circ h$.
2. The forward iterates $(f^n)_{n\ge 0}$ are bounded in the $C^r$ topology.

Explicitly, use the lifts $L_n=F^n-\lfloor F^n(0)\rfloor$, so $0\le L_n(0)<1$. Boundedness
means that $L_n$ and its derivatives through order $k$ are uniformly bounded on $[0,1]$.
When $\theta>0$ it also requires a single constant $B$ such that

$$
|D^k L_n(x)-D^k L_n(y)|\le B|x-y|^\theta
\qquad(n\ge0,\ x,y\in\mathbb R).
$$

At integer order the conjugacy has a continuous derivative of order $k$, not merely a
Lipschitz derivative of order $k-1$.

## Depends on

- [Rotation number of a lift](has-rotation-number.md), taken modulo $\mathbb Z$ on the circle
- [The successive derivative criterion](../../../Analysis/calculus-in-normed-spaces/smooth-maps/higher-differentiability-in-normed-spaces/the-successive-derivative-criterion.md)
- [Hölder continuity](../../../Analysis/partial-differential-equations/singularity-formation-for-the-euler-equations/holder.md)

## Proof depends on

- [A continuous invariant density from a forward derivative bound](a-continuous-invariant-density-from-a-forward-derivative-bound.md)
- [Compact subset](../../../Topology/compactness/compact-subsets/compact-subset.md)
- [The continuous image of a compact space is compact](../../../Topology/compactness/compact-image.md)
- [Arzelà–Ascoli for sequences](../../../Topology/uniform-spaces/arzela-ascoli-for-sequences.md)
- [Uniform limits of continuous functions are continuous](../../../Topology/uniform-spaces/uniform-limit-theorem.md)
- [Regularity of a composite](../../../Analysis/calculus-in-normed-spaces/smooth-maps/composition-of-smooth-maps/regularity-of-a-composite.md)
- [The partition formula for a derivative along a curve](../../../Analysis/calculus-in-normed-spaces/smooth-maps/fa-di-bruno-formula/the-partition-formula-for-a-derivative-along-a-c.md)
- [Higher regularity of the inverse](../../../Analysis/calculus-in-normed-spaces/local-inversion/regularity-of-the-inverse.md)
- [Products of bounded Lipschitz functions](../../../Topology/metric-spaces/lipschitz-maps/mul-of-abs-le.md)
- [Ergodicity of a circle rotation](../../ergodic-theory/ergodicity-of-circle-maps/ergodicity-of-a-circle-rotation.md)
- [Lipschitz maps are differentiable almost everywhere](../../../Analysis/real-functions/multivariable-calculus/partial-and-directional-derivatives/rademacher-s-theorem/lipschitz-maps-are-differentiable-almost-everywh.md)
- [Absolute continuity of a Lipschitz map on an interval](../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-of-a-lipschitz-map-on-an-interval.md)
- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md)

## Expansion

- For integral $r$, isolate compactness of the family $D(h^{-1}\circ R_t\circ h)$, $t\in\mathbb R$,
  in $C^{r-1}$ for a fixed orientation-preserving $C^r$ circle diffeomorphism $h$.
- At $r=m+1$ with $m\ge1$ integral, distinguish a $C^m$ inverse conjugacy $g$ with Lipschitz
  $D^mg$ and $f\circ g=g\circ R_\alpha$ from a $C^{m+1}$ one. The logarithm of the derivative,
  $\log Dg$, has Lipschitz derivative of order $m-1$. The identity to analyze almost everywhere is

    $$
    D^m\log(Df\circ g)=(D^m\log Dg)\circ R_\alpha-D^m\log Dg.
    $$

- If $v\in L^\infty(\mathbb T)$ and $v\circ R_\alpha-v$ agrees almost everywhere with a
  continuous function, recover a continuous representative of $v$. Separately, show that a
  Lipschitz function is $C^1$ if its derivative agrees almost everywhere with a continuous
  function. Almost everywhere refers to normalized length on the circle.

## Sources

The criterion is derived here. The following citations give the background and regularity conventions.

- Jean-Christophe Yoccoz, [*Conjugaison différentiable des difféomorphismes du cercle dont le nombre de rotation vérifie une condition diophantienne*](https://www.numdam.org/item/ASENS_1984_4_17_3_333_0/),
  Ann. Sci. ÉNS (4) 17 (1984), 333–359, Section 1, p. 335 (not read; unverified), on the criterion
  and noninteger orders, and Section 8.2, pp. 348–349 (not read; unverified), on the $C^\gamma$ classes.
- M. R. Herman, [*Sur la conjugaison différentiable des difféomorphismes du cercle à des rotations*](https://www.numdam.org/item/PMIHES_1979__49__5_0/),
  Publ. Math. IHÉS 49 (1979), Chapter IV (not read; unverified), on integer orders:
  Remark 1.1, p. 40 (not read; unverified), for compactness, Corollary 6.3.2, p. 51 (not read; unverified),
  for the Lipschitz derivative, 3.8 (not read; unverified), for $\log Dg$,
  proof of Theorem 6.4, pp. 52–53 (not read; unverified), for the almost-everywhere equation,
  4.2 (not read; unverified), for the continuous representative, and Lemma 3.10 (not read; unverified),
  for recovering a continuous derivative.

# Thickening turns closed convex decompositions into finite exact ones

Let \(D\) be bounded and nonempty, and suppose every \(x\in D\) belongs to the closed convex hull of \(D\setminus B(x,\varepsilon)\). Then each \(x\in\widetilde D=D+B(0,\varepsilon/2)\) belongs to the convex hull (without taking the closure) of \(\widetilde D\setminus B(x,\varepsilon/2)\).

## Proof outline

Write \(x=x_0+y\) with \(x_0\in D\) and \(\lVert y\rVert<\varepsilon/2\). Approximate \(x_0\) by a finite barycenter \(b\) of points at distance at least \(\varepsilon\) from \(x_0\). Choose the approximation so that \(z=x_0-b\) has norm less than \(\min(\varepsilon/2,\varepsilon/2-\lVert y\rVert)\). Translating each child by \(z+y\) puts it in \(\widetilde D\), makes the barycenter exactly \(x\), and puts every child at distance greater than \(\varepsilon/2\) from \(x\).

## Depends on

- [Dentability of nonempty bounded sets](../../dentability/dentable-set.md)
- [Convex set](../../../../../../Geometry/convex-geometry/convex-set.md)

## Proof depends on



## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Lemma 2.4 and complete proof

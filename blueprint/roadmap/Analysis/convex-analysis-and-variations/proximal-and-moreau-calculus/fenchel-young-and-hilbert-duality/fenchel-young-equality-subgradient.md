# Equality in Fenchel–Young is subgradient membership

For proper convex f on real normed X, f(x)+f*(L)=L(x) iff L∈∂f(x).

## Proof sketch

At a finite x, equality says the conjugate supremum is attained at x. This is equivalent to L(y)-f(y)≤L(x)-f(x) for every y, which rearranges to the native subgradient inequality. At an infinite x both equality and subgradient membership fail: properness gives f*(L)>-infinity and the native membership has an explicit finite-value guard.

## Depends on

- [Subdifferential of a convex function](../../subdifferential-calculus/convex-subdifferential.md)
- [Fenchel conjugate](../../fenchel-moreau-theorem/fenchel-conj.md)
- [Proper lower semicontinuous convex functions](../../subdifferential-calculus/sum-rules-and-qualification/convex-functions-and-normal-cones/proper-closed-convex-function.md)

## Proof depends on

- [Fenchel–Young inequality for a proper convex function](fenchel-young-inequality.md)
- [Membership in the convex subdifferential](../../subdifferential-calculus/mem-convex-subdifferential-iff.md)

## Sources

- Jean-Jacques Moreau, Proximité et dualité dans un espace hilbertien, Bulletin de la Société Mathématique de France 93 (1965), 273–299 — [source edition](https://www.numdam.org/item/BSMF_1965__93__273_0/), §2.c, equation(2.4) and the supporting affine-function proof, p.277.

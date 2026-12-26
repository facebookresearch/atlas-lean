# The principal logarithm continues from one side of its slit

Let $L$ be the principal logarithm on the slit plane $U=\mathbb C\setminus(-\infty,0]$. It admits local holomorphic continuation across the negative real ray from one side: there are $a>0$, the disc $D$ of centre $-a$ and radius $r\in(0,a)$, and a holomorphic function on $D$ that agrees with $L$ on $D\cap\{\operatorname{Im}z>0\}$. Yet there is no open set $W\supsetneq U$ and holomorphic $F:W\to\mathbb C$ with $F|_U=L$. Agreement on one side is different from agreement everywhere on the original domain.

## Depends on

- [Principal logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm.md): use the principal branch restricted to the slit plane; its assigned values on the cut elsewhere are not part of the data.
- [Holomorphic function element](holomorphic-function-element.md): a local continuation is represented on a disc, with agreement tested on the upper half of the disc.
- [Holomorphic function](../../cauchy-theory/cauchy-riemann-equations/holomorphic-function.md): holomorphy of $F$ on the open set $W$.
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): the disc of centre $-a$ and radius $r<a$ misses the origin, so its upper half lies in the slit plane.

## Proof depends on

- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): negation maps such a disc into the right half-plane. Composing the principal logarithm there with negation, and adding a suitable imaginary constant, gives a holomorphic branch agreeing on one side.
- [Principal argument](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-argument.md): the arguments on the two sides approach opposite ends of the principal interval. No single value at a strictly negative real point can be the limit from both sides. Any open set strictly enlarging the slit plane contains such a point, even if the first added point is the origin.

## Related topics

- [Discontinuity of the principal logarithm on the cut](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/principal-logarithm-on-the-cut.md): discontinuity with the conventional assigned value on the cut is related. Here the obstruction rules out every choice of new values, even though continuation from just one side exists.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=48), v4.5 (December 9, 2026), §2.1, Remark 2.1.3, printed pp. 48–49, with the meaning of extension to a larger open set in the preceding paragraph, p. 48. The higher-dimensional example requested in Exercise 2.1.15 is not part of this statement.
- Pinned Mathlib: [the two one-sided limits of the logarithm at a strictly negative real point](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Complex/Log.lean#L222-L248).

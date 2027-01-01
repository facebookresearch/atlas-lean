# Approximating a metric by semiample metrics on tensor powers

Let $X$ be a projective variety over an algebraically closed valued field $K$
as in the [section criterion](semiample-metric-on-an-ample-line-bundle.md).
Let $L$ be an ample line bundle on $X$ with a continuous bounded metric $h$.
Write $h^m$ for the induced metric on $L^{\otimes m}$, so the norm of a
pure tensor is the product of the norms of its factors.

Suppose that for every $\eta>0$ there are an integer $m\ge 1$ and a
semiample metric $q$ on $L^{\otimes m}$ such that for every $x\in X(K)$
and $v\in L_x^{\otimes m}$,

$$
e^{-m\eta}\|v\|_{h^m}\le \|v\|_q\le e^{m\eta}\|v\|_{h^m}.
$$

Then $h$ is semiample. The exponent $m$ and the metric $q$ may depend on
$\eta$ but must work simultaneously at all points. Taking $q=h^m$ for a
fixed positive $m$ gives the descent from a semiample tensor power.

## Depends on

- [Line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md)
- [Ample line bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/is-ample-line.md)
- [Semiample metric on an ample line bundle](semiample-metric-on-an-ample-line-bundle.md)

## Proof depends on

- [Semiample metric on an ample line bundle](semiample-metric-on-an-ample-line-bundle.md), for the common exponent in the section criterion applied to $q$.
- [Least upper bound](../../../Order/ordered-sets/preorders-partial-orders-and-bounds/supremum.md), to pass from the fibrewise comparison to sup norms.
- [Natural powers of the complex exponential](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/natural-powers-of-the-complex-exponential.md), with real argument, for the comparison on the $n$th tensor power and the product of three exponential factors.

## Expansion

Track the loss in the sup norm and the separate loss at the chosen point.
Use tolerance $m\eta$ in the section criterion for $q$, since its sections
in degree $n$ have degree $mn$ for $L$.

## Sources

This transfer is derived here from the section criterion for a semiample metric.

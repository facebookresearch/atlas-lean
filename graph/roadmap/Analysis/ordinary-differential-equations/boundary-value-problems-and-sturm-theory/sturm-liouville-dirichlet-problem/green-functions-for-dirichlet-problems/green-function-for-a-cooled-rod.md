# Green function for a rod with surface heat loss

Consider a rod of unit length with both ends held at zero temperature. With surface heat loss proportional to temperature and continuous heat input $f$ per unit length, its steady temperature satisfies $-u''+u=f$ with $u(0)=u(1)=0$. The Green function of this problem is

$$
g(x,y)=\frac{\sinh(\min\{x,y\})\,\sinh(1-\max\{x,y\})}{\sinh 1},\qquad 0\le x,y\le 1,
$$

where $\sinh t=(e^t-e^{-t})/2$.

## Depends on

- [Dirichlet realization of a second-order ordinary differential expression](second-order-dirichlet-realization.md)
- [Classical Green function for a second-order Dirichlet problem](classical-dirichlet-green-function.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Power series of the exponential function](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-exponential-power-series.md)

## Proof depends on

- [Uniqueness for the Sturm–Liouville Dirichlet problem on the closed unit interval](../sturm-liouville-uniqueness.md)
- [Two-solution formula for the Dirichlet Green function](two-solution-dirichlet-green-formula.md)
- [Endpoint solutions for steady heat flow with surface loss](rod-endpoint-solutions.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf), World Scientific, 2001, §10.3, Example 10.13, (10.24) and the two formulas for its Green function, p. 257.

## Related topics

- [Green's kernel of the Dirichlet Laplacian on $(0, 1)$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md)

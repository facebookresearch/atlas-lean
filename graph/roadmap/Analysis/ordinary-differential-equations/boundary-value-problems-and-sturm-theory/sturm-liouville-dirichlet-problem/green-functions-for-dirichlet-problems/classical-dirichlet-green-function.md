# Classical Green function for a second-order Dirichlet problem

Let $I=[0,1]$ and $Lu=au''+bu'+cu$, with continuous coefficients $a,b,c:I\to\mathbb C$ and $a$ nowhere zero. A Green function for $L$ with zero Dirichlet data is a continuous function $g:I^2\to\mathbb C$ with the following properties.

- Within the interior of each of the triangles $x\le y$ and $y\le x$ in $I^2$, the first two derivatives in $x$ exist. On each triangle separately those derivatives extend continuously to its closure.
- For $0<x,y<1$ with $x\ne y$, the slice $g(\cdot,y)$ satisfies $L_x g(x,y)=0$. For every $y\in I$, both $g(0,y)$ and $g(1,y)$ are zero.
- For $0<y<1$ the two traces of the first derivative satisfy

    $$
    a(y)\left(\lim_{x\downarrow y}\partial_x g(x,y)-\lim_{x\uparrow y}\partial_x g(x,y)\right)=1.
    $$

## Depends on

- [Dirichlet realization of a second-order ordinary differential expression](second-order-dirichlet-realization.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Partial derivative as the derivative of a coordinate slice](../../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/partial-deriv-spec.md)

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, chapter 10](https://www.math.ucdavis.edu/~hunter/book/ch10.pdf), World Scientific, 2001, §10.3, (10.9), p. 253, Definition 10.11, (10.14)–(10.16), pp. 254–255, and the nonvanishing leading coefficient at (10.19), p. 256.

## Related topics

- [Green's kernel of the Dirichlet Laplacian on $(0, 1)$](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-kernel.md)
- [Derivative jump of the Green kernel at the diagonal](../two-solution-green-kernels-on-the-line/deriv-within-kernel-jump.md)

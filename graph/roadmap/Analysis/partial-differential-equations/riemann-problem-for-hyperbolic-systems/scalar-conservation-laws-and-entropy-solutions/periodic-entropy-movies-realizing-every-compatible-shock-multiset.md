# Periodic entropy movies realizing every compatible shock multiset

Fix a circle of length $L>0$. Let $S_1,S_2$ be finite multisets of
ordered pairs $(h,l)$ of real numbers with $h > l$. Interpret $h$ as
the left trace of a downward shock and $l$ as its right trace. Suppose
the multisets give the same histogram derivative, that is,

$$
\sum_{(h,l)\in S_1}D(h,l)=\sum_{(h,l)\in S_2}D(h,l),\qquad
D(h,l)=\mathbf 1_{(l,h)}(z)\,dz-\frac{h-l}{2}(\delta_l+\delta_h),
$$

where the sums count multiplicities.

There are $\epsilon>0$ and two spatially periodic entropy solutions
$u_1,u_2$ of $u_t+(u^2/2)_x=0$ on this circle for $|t| < \epsilon$.
At time zero the multiset of shock traces of $u_i$ is exactly $S_i$.
Throughout the interval the shocks are noninteracting and follow $C^1$
curves, with $C^1$ pieces up to either side and continuous joins allowed.
At every such time the full value histograms agree:

$$
u_1(\cdot,t)_\#dx=u_2(\cdot,t)_\#dx,
$$

with $dx$ ordinary length. This includes the empty multisets. The common
initial histogram and shock positions are not prescribed.

## Depends on

- [Lax entropy condition for scalar conservation laws](lax-entropy-condition-for-scalar-shocks.md)
- [Transporting a measure along a function](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)

## Proof depends on

- [Burgers histogram derivative and the integral ambiguity lattice](burgers-histogram-derivative-and-the-integral-ambiguity-lattice.md)
- [Euler circuit criterion for directed multigraphs](../../../../ComputerScience/graph-algorithms/traversal-and-connectivity/hierholzer-s-algorithm-for-euler-circuits/exists-is-euler-circuit-iff.md)
- [Reconstruction along classical Burgers characteristics](reconstruction-along-classical-burgers-characteristics.md)
- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md)
- [Admissibility of decreasing Burgers jumps](../../../../Physics/fluid-mechanics/scalar-shocks-jump-relations-for-one-dimensional/burgers-decreasing-jump-admissible.md)

## Expansion

Order the jumps and continuous ramps around the circle and match the
total length of the flat pieces at each level. Control the time before
any ramp breaks or meets a shock, in both time directions.

## Sources

The periodic realization with matching histograms is derived here.

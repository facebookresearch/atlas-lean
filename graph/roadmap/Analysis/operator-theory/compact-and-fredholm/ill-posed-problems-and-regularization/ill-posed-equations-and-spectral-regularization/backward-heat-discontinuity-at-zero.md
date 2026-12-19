# Loss of continuous dependence for backward heat flow at zero

Let $C_b^\infty(\mathbb R)$ consist of the smooth real functions on $\mathbb R$ that are bounded together with every derivative. Give it the topology defined by the seminorms

$$
p_j(g)=\sup_{x\in\mathbb R}|g^{(j)}(x)|,\qquad j=0,1,2,\ldots,\quad g^{(0)}=g.
$$

For every fixed real $t>0$, evolution by $\partial_t u=-\partial_x^2u$ fails to be continuous at zero in this topology, already on the following data. For each positive integer $m$ put $f_m(x)=e^{-m}\sin(mx)$. The map on $\{0\}\cup\{f_m:m\ge 1\}$, with the induced topology, taking the zero function to zero and $f_m$ to $x\mapsto e^{m^2t-m}\sin(mx)$ is discontinuous at zero as a map into $C_b^\infty(\mathbb R)$.

## Depends on

- [Sine solutions of the backward heat equation](backward-heat-sine-solutions.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Extended supremum norm on a set](../../../../sequences-and-series/convergence/uniform-convergence/normal-convergence-of-series-of-functions/sup-norm-on.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Uniform decay of the initial sine data in every derivative order](uniform-decay-of-sine-data.md)
- [Growth of backward heat modes at fixed positive time](positive-time-growth-of-sine-modes.md)

## Sources

- John K. Hunter, [*Notes on Partial Differential Equations*](https://www.math.ucdavis.edu/~hunter/pdes/pde_notes.pdf#page=138), UC Davis, revised June 18, 2014, §5.1.3, the backward equation preceding Example 5.6 and the failure of continuous dependence in Example 5.6, p. 132.

## Related topics

- [Hadamard well-posedness and ill-posedness of operator equations](hadamard-well-posed-operator-equation.md)

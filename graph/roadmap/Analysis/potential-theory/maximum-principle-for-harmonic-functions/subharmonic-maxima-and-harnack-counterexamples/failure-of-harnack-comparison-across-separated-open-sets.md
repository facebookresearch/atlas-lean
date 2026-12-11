# Failure of Harnack comparison across disjoint open pieces

Let $\Omega$ be the union of disjoint nonempty open sets $\Omega_1,\Omega_2\subset\mathbb R^n$. For each $M>0$, define a function on $\Omega$ by $u_M=1$ on $\Omega_1$ and $u_M=M$ on $\Omega_2$. It is positive and harmonic on $\Omega$. For fixed $x\in\Omega_1$ and $y\in\Omega_2$, the ratio $u_M(y)/u_M(x)=M$ is unbounded as $M$ varies. In particular no finite constant chosen independently of the harmonic function can compare its values across these two pieces.

## Depends on

- [Real $n$-space with the Euclidean norm](../../../function-spaces/radial-sobolev-embedding/rn.md)
- [Topological space](../../../../Topology/topological-spaces/topological-space.md)
- [Connected space](../../../../Topology/general-topology/connectedness/connected-space.md): the disjoint open pieces form a separation of their union.
- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md)

## Proof depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): around each point the function is constant, hence all its first and second derivatives there vanish.
- [Is Harmonic On](../../../not-yet-classified/amr22-problem3027/is-harmonic-on.md): the sum of the pure second derivatives vanishes on each of the two open sets.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=134), UC San Diego lecture notes, June 9, 2003, §43.1, Remark 43.22, second example, p. 912, following Theorem 43.21, (43.27), p. 911; Definition 43.10, p. 904.

## Related topics

- [Harnack's inequality for harmonic functions](../harnack-inequality.md): a connected comparison region lies in a single component.

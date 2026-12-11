# Holomorphic extension from an off-center ball section

Let $U=\{(z,w)\in\mathbb C^2:|z|^2+|w-1|^2<4\}$ and $L=\{w=0\}$. The section $U\cap L$ identifies with the disc $D=\{|z|<\sqrt{3}\}$. Suppose $f:D\to\mathbb C$ is holomorphic and admits no holomorphic continuation through any point of $\partial D$.

There exists a holomorphic $F:U\to\mathbb C$ such that $F(z,0)=f(z)$ for every $z\in D$. The prescription $(z,w)\mapsto f(z)$ alone does not define such a function on all of $U$: the first-coordinate projection of $U$ is $\{|z|<2\}$, strictly larger than $D$. Restriction to $w=0$ recovers $f$ only on $D$, not on this larger disc.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): $U$ is the Euclidean open ball of radius $2$ centered at $(0,1)$, not the unit ball centered at the origin.
- [Linear map](../../../../Algebra/modules/linear-map.md): the line $L$ is the kernel of $(z,w)\mapsto w$; the section is $U\cap L$, not the whole kernel. The competing projection is $(z,w)\mapsto z$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is complex differentiability on the indicated open set; on the section it is tested in the coordinate $z$.
- [Boundary of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/boundary-of-subset.md): the noncontinuation hypothesis concerns the circle $\partial D$ in the one-variable plane.

## Proof depends on

- [Chain rule for Jacobian matrices](../../../real-functions/multivariable-calculus/jacobian-matrix/jacobian-matrix-comp.md): for the independent construction in the description, compose the slice function with a holomorphic map from the ball into $D$ that is the identity in the $z$ coordinate on $w=0$. The real chain rule gives a composition of complex-linear derivatives, hence a holomorphic extension.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=146), v4.5 (December 9, 2026), §4.5, Example 4.5.2 and Figure 4.6, printed p. 146. The example states the slice radius, the failure of extension by first-coordinate projection, and the existence of an extension. An explicit construction is posed as an exercise in [Exercise 4.5.1, p. 147](https://www.jirka.org/scv/scv.pdf#page=147). The example also invokes vanishing of the ball’s first Dolbeault cohomology (the ball case is posed in [Exercise 4.4.17, p. 145](https://www.jirka.org/scv/scv.pdf#page=145)); [Theorem 4.5.3, pp. 147–148](https://www.jirka.org/scv/scv.pdf#page=147), gives a general sufficient condition for extension. The construction in the description is an independent verification of the exercise, using holomorphic composition as in [Theorem 1.3.5, p. 29](https://www.jirka.org/scv/scv.pdf#page=29).

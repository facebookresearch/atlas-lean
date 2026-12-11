# Holomorphic extension from an off-center ball section

Let $U=\{(z,w)\in\mathbb C^2:|z|^2+|w-1|^2<4\}$ and $L=\{w=0\}$. The section $U\cap L$ identifies with the disc $D=\{|z|<\sqrt{3}\}$. Suppose $f:D\to\mathbb C$ is holomorphic and admits no holomorphic continuation through any point of $\partial D$.

There is a holomorphic $F:U\to\mathbb C$ with $F(z,0)=f(z)$ on $D$. But the prescription $F(z,w)=f(z)$ is not defined throughout $U$: the first-coordinate projection of $U$ is the larger disc $\{|z|<2\}$. The extension does not continue $f$ across the boundary of its one-variable disc.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): $U$ is the Euclidean open ball of radius $2$ centered at $(0,1)$, not the unit ball centered at the origin.
- [Linear map](../../../../Algebra/modules/linear-map.md): the section is the kernel of $(z,w)\mapsto w$, whereas the naive extension uses the projection $(z,w)\mapsto z$.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): holomorphy is complex differentiability on the indicated open set; on the section it is tested in the coordinate $z$.

## Proof depends on

- [Dolbeault complex and cohomology](../../../../AlgebraicGeometry/hodge-theory/kahler-hodge-theory/dolbeault-complex-and-cohomology.md): Lebl notes that $H^{0,1}_{\bar\partial}(U)=0$. The hyperplane extension theorem uses vanishing on the ball, not on the one-variable section.

## Expansion

Attach the ball case of the first Dolbeault cohomology vanishing used in Example 4.5.2, p. 146 (the ball extension of the preceding vanishing result is posed in Exercise 4.4.17), and the function case of the affine hyperplane extension theorem (Theorem 4.5.3, pp. 147–148).

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=146), v4.5 (December 9, 2026), §4.5, Example 4.5.2 and Figure 4.6, printed p. 146. The example states the slice radius, the failure of extension by first-coordinate projection, and the existence of an extension. An explicit construction is posed as an exercise in [Exercise 4.5.1, p. 147](https://www.jirka.org/scv/scv.pdf#page=147). [Theorem 4.5.3, pp. 147–148](https://www.jirka.org/scv/scv.pdf#page=147), gives the cohomological extension argument.

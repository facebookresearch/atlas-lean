# Fitting a Hartogs figure inside the negative Levi model

Let $n\ge2$ and write $(z_1,z',w)\in\mathbb C\times\mathbb C^{n-2}\times\mathbb C$. Suppose that near the origin the open set $U$ is given by

$$\operatorname{Im}w>-|z_1|^2+\sum_{j=2}^{n-1}\sigma_j|z_j|^2+E(z_1,z',\operatorname{Re}w),$$

where $\sigma_j\in\{-1,0,1\}$ and $E$ is a smooth real-valued function of the real coordinates of its arguments, of order $O(\|(z_1,z',\operatorname{Re}w)\|^3)$ at zero. There exist $\lambda,s>0$ and $0<\epsilon<\min(\lambda,s)$ with the following property. Put

$$P=\{|z_1|<\lambda+\epsilon,\quad |z_j|<\epsilon\ (2\le j<n),\quad |w-is|<s+\epsilon\}.$$

Then the open figure

$$H=\{(z_1,z',w)\in P:\ |z_1|>\lambda-\epsilon\ \text{or}\ |w-is|<\epsilon\}$$

lies inside $U$, and every holomorphic function on $H$ has a holomorphic extension to $P$. The origin is in $P$ since $|0-is|=s$, but it is not in $H$. In dimension two there are no $z'$ coordinates.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)
- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Eventual domination by one constant](../../../asymptotic-analysis/big-o-along-a-filter/eventual-domination-by-one-constant.md)
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)
- [A thickening of a compact set stays inside an open set containing it](../../../../Topology/metric-spaces/compact-set-thickening-in-an-open-set.md)
- [The two-block Hartogs figure](../../several-complex-variables/hartogs-extension-theorem/hartogs-figure/two-block-figure.md)
- [Holomorphic extension from the figure to the full polydisc](../../several-complex-variables/hartogs-extension-theorem/hartogs-figure/extension-to-the-polydisc.md)
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md)

## Expansion

The missing estimates and extension results are:

- A uniform positive margin in the model inequality for some $\lambda,s>0$ on both the side $|z_1|=\lambda$, $z'=0$, $|w-is|\le s$ and the cap $|z_1|\le\lambda$, $z'=0$, $w=is$.
- A uniform bound tending to zero with $\epsilon$ for the distance from points of $H$ to the union of these two sets.
- Containment of the two-block figure $H^{1,n-1}_{a,b}$ in the image of $H$ under the coordinatewise normalization of $P$ to the unit polydisc, for $a=(\lambda-\epsilon)/(\lambda+\epsilon)$ and $b=\epsilon/(s+\epsilon)$.
- Agreement of the extension with the original function on the entire cap $|w-is|<\epsilon$ in $P$, with no further restriction on $z'$.

## Related topics

- [Gluing a Hartogs extension from agreement on the cap](hartogs-figure-polydisc-extension.md)
- [Hartogs extension theorem](../../several-complex-variables/hartogs-extension-theorem/hartogs-extension.md): this theorem removes a compact hole. Here the missing part of the figure reaches the boundary of the filled polydisc, so the compact-hole hypothesis is unavailable.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=76), v4.5 (December 9, 2026), §2.3, proof of Theorem 2.3.11, p. 76, and Figure 2.9, p. 77. The proof uses the negative quadratic direction and thickens a side and a translated disc. For the normalized two-block figure and its extension theorem, see §2.1, Theorem 2.1.4, pp. 49–50.

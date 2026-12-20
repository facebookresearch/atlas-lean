# Fitting a Hartogs figure inside the negative Levi model

Let $n\ge2$ and write $(z_1,z',w)\in\mathbb C\times\mathbb C^{n-2}\times\mathbb C$. Suppose that near the origin the open set $U$ is given by

$$\operatorname{Im}w>-|z_1|^2+\sum_{j=2}^{n-1}\sigma_j|z_j|^2+E(z_1,z',\operatorname{Re}w),$$

where $\sigma_j\in\{-1,0,1\}$ and $E$ is a smooth real-valued function of the real coordinates of its arguments, of order $O(\|(z_1,z',\operatorname{Re}w)\|^3)$ at zero. There exist $\lambda,s>0$ and $0<\epsilon<\min(\lambda,s)$ with the following property. Put

$$P=\{|z_1|<\lambda+\epsilon,\quad |z_j|<\epsilon\ (2\le j<n),\quad |w-is|<s+\epsilon\}.$$

Then the open figure

$$H=\{(z_1,z',w)\in P:\ |z_1|>\lambda-\epsilon\ \text{or}\ |w-is|<\epsilon\}$$

lies inside $U$, and every holomorphic function on $H$ has a holomorphic extension to $P$. The origin is in $P$ since $|0-is|=s$, but it is not in $H$. In dimension two there are no $z'$ coordinates.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md): each factor of $P$ is an open complex disc. The side and the cap are open subsets of this same product.
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md): the cubic bound means that near zero the absolute value of $E$ is at most a constant times the cube of the Euclidean norm of its arguments.
- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): the function and its extension are complex differentiable on their respective open sets.

## Proof depends on


- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): first use the compact side $|z_1|=\lambda$, $z^{\prime}=0$, $|w-is|\le s$ and the compact cap $|z_1|\le\lambda$, $z^{\prime}=0$, $w=is$. On the side $\operatorname{Im}w\ge0$, $|\operatorname{Re}w|\le s$: choose $\lambda$ small and $0<s\le\lambda$ small enough for the chart, so $|E|\le C(2\lambda)^3<\lambda^2/2$. On the cap $|E|\le C|z_1|^3$, so the right-hand side of the model inequality is nonpositive while $\operatorname{Im}w=s>0$. Both compact sets are therefore in $U$.
- [The distance to a nonempty set vanishes exactly on its closure](../../../../Topology/metric-spaces/distance-to-a-set-vanishes-exactly-on-the-closure.md): the complement of $U$ is closed, so the distance to it is positive at every point of the compact side and cap.
- [A continuous function attains its minimum on a nonempty compact set](../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md): that continuous distance has a positive minimum on their union. Take $\epsilon$ small enough compared with the minimum: moving $z_1$ radially to the circle or the closed cap disc, setting $z^{\prime}=0$, and projecting $w$ to the side disc or the cap center moves each coordinate by at most $\epsilon$. Thus the entire open figure stays in $U$.
- [Identity theorem for holomorphic maps](../../../../Geometry/differential-geometry/differentiable-manifolds/complex-geometry/identity-and-open-mapping-theorems-for-holomorph/holomorphic-identity-on-connected-comple.md): to fill the figure, use the unit coordinates $x=z_1/(\lambda+\epsilon)$, $y=(z^{\prime}/\epsilon,(w-is)/(s+\epsilon))$. Put $a=(\lambda-\epsilon)/(\lambda+\epsilon)$ and $b=\epsilon/(s+\epsilon)$. In the unit product the standard two-block figure $|x|>a$ or $\max_j|y_j|<b$ lies in the image of $H$: its second piece requires more small coordinates than the cap when $n>2$. Extension from this subfigure gives a function on the whole product. It agrees with the original on all of $H$ by the identity theorem, since the side and cap are connected and overlap.
- [Gluing a Hartogs extension from agreement on the cap](hartogs-figure-polydisc-extension.md)

## Expansion

Complete the unconditional holomorphic extension from the standard two-block Hartogs figure with one annular coordinate to its full unit polydisc (Lebl, Theorem 2.1.4, pp. 49–50). The inner Cauchy integral must be shown holomorphic on the inner polydisc with the full second block, using the holomorphic kernel and differentiation under the integral in the parameter variables. It must also be shown to equal the given function on the inner cap by the one-variable Cauchy integral formula. These two conclusions give the hypotheses of the gluing lemma. Apply the resulting extension after the indicated translation and scaling, and use the identity theorem to obtain agreement on the entire thicker figure.

## Related topics

- [Hartogs extension theorem](../../several-complex-variables/hartogs-extension-theorem/hartogs-extension.md): this theorem removes a compact hole. Here the missing part of the figure reaches the boundary of the filled polydisc, so the compact-hole hypothesis is unavailable.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=76), v4.5 (December 9, 2026), §2.3, proof of Theorem 2.3.11, p. 76, and Figure 2.9, p. 77. The proof uses the negative quadratic direction and thickens a side and a translated disc. For the normalized two-block figure and its extension theorem, see §2.1, Theorem 2.1.4, pp. 49–50.

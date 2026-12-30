# Local complexification in independent conjugate coordinates

**Theorem (Lebl, §3.1, Proposition 3.1.5, local form).** Let $m\in\mathbb Z_{\ge 1}$ and let $f$ be a complex-valued real-analytic function on a neighborhood of $0$ in $\mathbb C^m$. Write $z,\zeta\in\mathbb C^m$ for the two independent coordinates and $\bar z$ for the coordinatewise conjugate of $z$. There is a unique holomorphic germ $F$ at $(0,0)$ in $\mathbb C^m\times\mathbb C^m$ whose representative satisfies $F(z,\bar z)=f(z)$ for all $z$ sufficiently close to $0$. The set $\{(z,\zeta):\zeta=\bar z\}$ is the conjugate diagonal.

## Proof depends on

- [Holomorphic extension of real-analytic data from a real coordinate domain](holomorphic-extension-of-real-analytic-data-from-a-real-coordinate-domain.md): extend the real coordinate arguments before changing to the independent coordinates $z$ and $\zeta$.
- [Holomorphic maps of several complex variables are analytic](analytic-on-nhd-of-differentiable-on.md): the holomorphic difference of two representatives is given near the origin by its convergent Taylor series.

## Proof

Write $z=x+iy$ with $x,y\in\mathbb R^m$, and extend the real-analytic function $(x,y)\mapsto f(x+iy)$ to a holomorphic function $H(X,Y)$ near $(0,0)$ in $\mathbb C^m\times\mathbb C^m$. Use Lebl’s coordinate substitution with $z$ and $\zeta$ independent:

$$F(z,\zeta)=H\left(\frac{z+\zeta}{2},\frac{z-\zeta}{2i}\right).$$

The substitution is complex-linear and sends the origin to the origin, so the composition is holomorphic near $(0,0)$. On $\zeta=\bar z$ the two arguments of $H$ are $x$ and $y$, giving $F(z,\bar z)=f(z)$.

For uniqueness, take the difference $K=F_1-F_2$ of two holomorphic representatives on a common neighborhood of $(0,0)$. The restriction $g(z)=K(z,\bar z)$ is zero near $0$. On this restriction, the Wirtinger derivatives are $\partial_{z_j}=(\partial_{x_j}-i\partial_{y_j})/2$ and $\partial_{\bar z_j}=(\partial_{x_j}+i\partial_{y_j})/2$ for $1\le j\le m$. By the chain rule and holomorphicity of $K$, differentiating $g$ by either operator restricts the corresponding derivative $\partial_{z_j}K$ or $\partial_{\zeta_j}K$ to the conjugate diagonal. Iterating gives, for all multi-indices $\alpha,\beta$,

$$0=(\partial_z^\alpha\partial_{\bar z}^\beta g)(0)=(\partial_z^\alpha\partial_\zeta^\beta K)(0,0).$$

Every Taylor coefficient of $K$ at $(0,0)$ is therefore zero. Its Taylor series converges to $K$ near $(0,0)$, so the two representatives agree as germs.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf#page=106), v4.5 (December 9, 2026), §3.1, real-to-conjugate coordinate substitution on p. 106, Lemma 3.1.4 on pp. 106–107, and [Proposition 3.1.5 on p. 107](https://www.jirka.org/scv/scv.pdf#page=107).

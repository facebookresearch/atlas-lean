# Maxwell Equal-Area Construction as Convex Envelope

The thermodynamically correct free energy is the convex envelope of a nonconvex model free energy. On each coexistence interval the envelope is affine, its endpoints share a common tangent, and they satisfy Maxwell's equal-area rule for the pressure.

Let $-\infty \le a < b \le \infty$ and let $f : (a, b) \to \mathbb{R}$ be continuously differentiable, playing the role of a Helmholtz free energy per particle as a function of specific volume $v$. Assume $f \ge \ell$ on $(a, b)$ for some affine $\ell$. Define, for $v \in (a, b)$,

$$
f^{\ast\ast}(v) = \sup \{ \ell(v) : \ell \text{ affine}, \ \ell \le f \text{ on } (a, b) \} .
$$

Then:

1. $f^{\ast\ast}$ is a real-valued convex function with $f^{\ast\ast} \le f$, every convex $g : (a, b) \to \mathbb{R}$ with $g \le f$ satisfies $g \le f^{\ast\ast}$, and $f^{\ast\ast}$ coincides on $(a, b)$ with the Legendre-Fenchel biconjugate of $f$ extended by $+\infty$ outside $(a, b)$.
2. The set $U = \{ v : f^{\ast\ast}(v) < f(v) \}$ is open. If $(v_1, v_2)$ is a connected component of $U$ with $a < v_1 < v_2 < b$, then $f^{\ast\ast}(v_i) = f(v_i)$ for $i = 1, 2$, $f^{\ast\ast}$ is affine on $[v_1, v_2]$, and

    $$
    f'(v_1) = f'(v_2) = \frac{f(v_2) - f(v_1)}{v_2 - v_1} .
    $$

3. With pressure $p = -f'$ and coexistence pressure $p^\ast = p(v_1) = p(v_2)$, Maxwell's equal-area rule holds:

    $$
    \int_{v_1}^{v_2} \big( p(v) - p^\ast \big) \, dv = 0 .
    $$

4. Conversely, if $a < u_1 < u_2 < b$ and $f'(u_1) = f'(u_2) = -p^\ast$, then the equal-area rule on $[u_1, u_2]$ holds if and only if the tangent line to $f$ at $u_1$ passes through $(u_2, f(u_2))$; if moreover this common tangent line lies below $f$ on all of $(a, b)$, then $f^{\ast\ast}$ equals that line on $[u_1, u_2]$.

## Context

Mean-field equations of state such as van der Waals produce nonconvex free energies with unstable loops; the convex envelope replaces each loop by a liquid-vapour coexistence plateau. The equal-area rule is the classical recipe for vapour pressures and coexisting densities, and the envelope formulation is how ensemble equivalence and large-deviation theory recover it.

## Depends on

None.

## Proof depends on

None.

## Expansion

Item 1 is the Fenchel-Moreau theorem in one variable: affine minorants of slope $s$ have best intercept $-f^\ast(s)$, and a supremum of affine functions is convex. Openness of $U$ follows from continuity of $f$ and of the finite convex function $f^{\ast\ast}$; the key sub-lemma is that the convex envelope of a continuous function is affine on every component of $\{ f^{\ast\ast} < f \}$, since otherwise a slightly raised chord would give a larger convex minorant. At an endpoint $v_1$ the right derivative of $f^{\ast\ast}$ equals the slope $m$ of the segment and belongs to its subdifferential, so $f(v) \ge f(v_1) + m (v - v_1)$ on both sides of $v_1$, forcing $f'(v_1) = m$, and similarly at $v_2$. The equal-area identity is then $\int_{v_1}^{v_2} p \, dv = f(v_1) - f(v_2) = -m (v_2 - v_1) = p^\ast (v_2 - v_1)$, and item 4 is the same computation read backwards together with the definition of $f^{\ast\ast}$ as a supremum of affine minorants. Prerequisites are the one-dimensional Fenchel-Moreau theorem, the affine-on-components lemma for convex envelopes, and one-sided derivatives and subdifferentials of convex functions.

## Sources

- [H. Touchette, The large deviation approach to statistical mechanics, Phys. Rep. 478 (2009) 1-69, Sec. 5](https://doi.org/10.1016/j.physrep.2009.05.002)

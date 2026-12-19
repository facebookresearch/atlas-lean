# Distortion function of a hermitian line bundle

**Definition (Moriwaki, §1.2, p. 10).** Let $X$ be a projective complex manifold, let $\Omega$ be a volume form on $X$ with $\int_X\Omega=1$, and let $\bar H=(H,h)$ be a holomorphic line bundle with a smooth hermitian metric $h$. Equip the space $H^0(X,H)$ of global holomorphic sections with the inner product

$$
\langle s,t\rangle_{\bar H,\Omega}=\int_X h(s,t)\,\Omega.
$$

For an orthonormal basis $s_1,\dots,s_r$ of this space, where $r=\dim_{\mathbb C}H^0(X,H)$, the distortion function at $x\in X$ is

$$
\operatorname{dist}(\bar H,\Omega)(x)=\sum_{i=1}^r h_x(s_i(x),s_i(x)).
$$

The value is independent of the orthonormal basis. If $H^0(X,H)$ is zero, the function is identically zero. In the positive-bundle case in §1.2, the measure is the [normalized curvature volume form](normalized-curvature-volume-form.md).

## Sources

- A. Moriwaki, “Continuity of volumes on arithmetic varieties”, J. Algebraic Geom. 18 (2009), 407–457, arXiv:math/0612269 (version 2), <https://arxiv.org/abs/math/0612269v2>: §1.2, p. 10, and Conventions and terminology 5, p. 4.

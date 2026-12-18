# Vertical and horizontal gradients on the unit tangent bundle

From the Sasaki splitting $T(SM) = \mathbb{R} X \oplus \mathcal{H}_\perp \oplus \mathcal{V}$ on the unit tangent bundle of a Riemannian $n$-manifold $(M, g)$, the vertical gradient $\overset{v}{\nabla}$ and horizontal gradient $\overset{h}{\nabla}$ map $C^\infty(SM)$ to sections of $\mathcal{Z} = v^\perp$, with formal $L^2$-adjoints $-\overset{v}{\operatorname{div}}$ and $-\overset{h}{\operatorname{div}}$.

Let $(M, g)$ be a smooth Riemannian manifold of dimension $n \ge 2$ with Levi-Civita connection $\nabla$, Riemann curvature tensor $R$, and unit tangent bundle $SM$ equipped with the Sasaki metric $G$. Define the rank-$(n - 1)$ vector bundle

$$
\mathcal{Z} := \bigl\{(x, v, w) \in \pi^* TM : g_x(w, v) = 0\bigr\} \longrightarrow SM,
$$

equipped with the induced fiber inner product and the covariant derivative $X$ along geodesic flow lines ($X Z(x, v) = D_t Z(\varphi_t(x, v))|_{t=0}$). Using the orthogonal Sasaki splitting $T(SM) = \mathbb{R} X \oplus \mathcal{H}_\perp \oplus \mathcal{V}$ where both $\mathcal{H}_\perp$ and $\mathcal{V}$ identify canonically with $\mathcal{Z}$, the Sasaki gradient of $u \in C^\infty(SM)$ decomposes as

$$
\nabla_G u = (X u) X + \overset{h}{\nabla} u + \overset{v}{\nabla} u,
$$

defining the **horizontal gradient** $\overset{h}{\nabla} : C^\infty(SM) \to C^\infty(SM; \mathcal{Z})$ and **vertical gradient** $\overset{v}{\nabla} : C^\infty(SM) \to C^\infty(SM; \mathcal{Z})$, with formal $L^2(SM)$-adjoints $-\overset{h}{\operatorname{div}}$ and $-\overset{v}{\operatorname{div}}$.

## Remarks

Writing $R_v(w) := R_x(w, v) v$ on $\mathcal{Z}_{(x,v)}$ (in the convention where the unit sphere has $R_v = \mathrm{id}$), these operators satisfy the structural commutators (Paternain–Salo–Uhlmann 2015, Lemma 2.1; 2023, Lemma 14.1.6):

$$
[X, \overset{v}{\nabla}] = -\overset{h}{\nabla}, \qquad [X, \overset{h}{\nabla}] = R_v \overset{v}{\nabla}, \qquad \overset{h}{\operatorname{div}} \overset{v}{\nabla} - \overset{v}{\operatorname{div}} \overset{h}{\nabla} = (n - 1) X.
$$

## Depends on

- [Canonical contact structure on the unit tangent bundle](../anosov-and-contact-flows/canonical-contact-structure-on-unit-tangent-bundle.md)
- [Horizontal–vertical splitting of the unit tangent bundle](../anosov-and-contact-flows/horizontal-vertical-is-compl.md)
- [Sectional curvature](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/curvature-of-riemannian-manifolds/sectional-curvature.md)

## Proof depends on

None.

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Invariant distributions, Beurling transforms and tensor tomography in higher dimensions*, Math. Ann. 363 (2015), no. 1–2, 305–362, §2 and Lemma 2.1, [DOI: 10.1007/s00208-015-1169-0](https://doi.org/10.1007/s00208-015-1169-0).
- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, §14.1, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).
- G. Knieper, *Hyperbolic dynamics and Riemannian geometry*, in *Handbook of Dynamical Systems*, Vol. 1A, North-Holland, 2002, 453–545, [DOI: 10.1016/S1874-575X(02)80008-X](https://doi.org/10.1016/S1874-575X(02)80008-X).

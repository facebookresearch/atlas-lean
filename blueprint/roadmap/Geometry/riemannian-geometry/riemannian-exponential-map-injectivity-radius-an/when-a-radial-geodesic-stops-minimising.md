# When a radial geodesic stops minimising

Fix a point $p$ of a connected, complete, smooth finite-dimensional Riemannian manifold without boundary. Take the positive metric, its intrinsic distance $d$ and the genuine exponential $E=\exp_p$. Starting in a unit direction $u$, the shot $\gamma(t)=E(tu)$ has length $t$ up to time $t\geq0$. For how long is there no shorter route to its endpoint?

## Expansion

- Define $c(u)$ as the supremum of finite times with $d(p,\gamma(t))=t$. Equality holds through a finite cut time, or at every finite time if the cut time is infinite. For $s>0$, the strict-extension domain contains $su$ exactly when $s<c(u)$.
- For the Jacobi field starting with $J_w(0)=0$ and $D_tJ_w(0)=w$, show $J_w(t)=dE_{tu}(tw)$. At $t>0$ the multiplicity of conjugacy along this shot is the dimension of the kernel of this differential.
- At every $0<t<c(u)$ the unit-speed segment to $\gamma(t)$ is the unique minimiser with that parametrisation and $dE_{tu}$ is nonsingular.
- Given a minimising shot of length $t>0$, it ends at its cut time exactly when it first becomes conjugate there or a different minimiser arrives there, with both possibilities allowed.
- Identify the pointwise radius at $p$ with the infimum of $c(u)$ over the unit sphere in $T_pM$, with empty infimum $+\infty$, by testing open tangent balls.

## Depends on

- [Geodesic exponential](is-riemannian-exp.md)
- [Strict radial extension](injectivity-domain.md)
- [Pointwise radius](injectivity-radius-at.md)
- [Jacobi fields along a geodesic](../covariant-derivatives-along-curves-jacobi-fields/is-jacobi-field.md)
- [Conjugate times along a specified geodesic](../covariant-derivatives-along-curves-jacobi-fields/are-conjugate-along.md)

## Proof depends on

- [The exponential at zero](apply-zero.md)
- [Zero in the extension domain](zero-mem-injectivity-domain.md)
- [Geodesic velocity curves](../geodesic-flow/is-geodesic-velocity-curve.md)
- [Metric and geodesic completeness](../hopf-rinow-theorem/hopf-rinow.md)

## Sources

- J. Gallier and J. Quaintance, [*Differential Geometry and Lie Groups: A Computational Perspective*, I](https://www.engineering.upenn.edu/~jean/diffgeom-spr-I.pdf), 9 October 2025, §§16.2–3, 17.4–8, especially Props. 17.26 and 17.32 (pp. 515–516 and 523). The former proves the kernel criterion; the latter states the alternative and refers elsewhere for its proof.
- [Tau Ceti Riemannian geometry roadmap, R4.6](https://github.com/TauCetiProject/TauCetiRoadmap/blob/8cc2f79f60ebc394160c214a3d0abd16c3c0aff9/TauCetiRoadmap/RiemannianGeometry/README.md#L2588-L2600), for the scope of the cut-time comparison.

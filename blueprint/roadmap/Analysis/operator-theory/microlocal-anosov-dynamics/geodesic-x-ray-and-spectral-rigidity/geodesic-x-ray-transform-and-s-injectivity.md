# Tensorial geodesic X-ray transform and solenoidal injectivity

The tensorial geodesic X-ray transform $I_m$ integrates a symmetric covariant $m$-tensor field along every maximal geodesic (on a simple manifold) or every closed geodesic (on a closed Anosov manifold); $I_m$ is $s$-injective when its kernel consists precisely of potential tensors $D p$ (vanishing on $\partial M$ when a boundary is present).

Let $(M, g)$ be a smooth Riemannian manifold of dimension $n \ge 2$, let $m \ge 0$ be an integer, and let $f \in C^\infty(M; S^m T^*M)$ with unit-bundle pullback $\pi_m^* f(x, v) = f_x(v, \dots, v)$.

**Simple manifold setting.** If $(M, g)$ is a simple manifold with influx boundary $\partial_+ SM = \{(x, v) \in \partial SM : g_x(v, \nu(x)) \ge 0\}$ and exit time $\tau : \partial_+ SM \to [0, \infty)$, the **geodesic X-ray transform** $I_m : C^\infty(M; S^m T^*M) \to C^\infty(\partial_+ SM)$ is defined by

$$
(I_m f)(x, v) := \int_0^{\tau(x, v)} f_{\gamma_{x,v}(t)}\bigl(\dot{\gamma}_{x,v}(t), \dots, \dot{\gamma}_{x,v}(t)\bigr)\,dt.
$$

**Closed Anosov manifold setting.** If $(M, g)$ is a closed manifold whose unit geodesic flow is Anosov with primitive closed geodesics $\mathcal{P}$, the **closed-geodesic X-ray transform** $I_m$ maps $f \in C^\infty(M; S^m T^*M)$ to the family of orbit averages

$$
(I_m f)(\gamma) := \frac{1}{\ell(\gamma)} \int_0^{\ell(\gamma)} f_{\gamma(t)}\bigl(\dot{\gamma}(t), \dots, \dot{\gamma}(t)\bigr)\,dt \qquad (\gamma \in \mathcal{P}).
$$

**Solenoidal injectivity ($s$-injectivity).** For $m = 0$, $I_0$ is defined to be **injective** when $\ker I_0 = \{0\}$. For $m \ge 1$, because $I_m(D p) = 0$ for every $p \in C^\infty(M; S^{m-1} T^*M)$ (with $p|_{\partial M} = 0$ in the boundary case) by the fundamental theorem of calculus along geodesics, $I_m$ is defined to be **solenoidally injective** (**$s$-injective**) when

$$
\ker I_m = \bigl\{D p : p \in C^\infty(M; S^{m-1} T^*M),\ p|_{\partial M} = 0\bigr\}
$$

(omitting the boundary condition on a closed manifold); equivalently, $I_m$ is injective on divergence-free (solenoidal) tensors. In Euclidean domains, $I_0$ reduces to the classical X-ray / Radon transform.

## Depends on

- [Simple Riemannian manifold](simple-riemannian-manifold.md)
- [Symmetric tensor fields and solenoidal-potential decomposition](symmetric-tensor-fields-and-potential-solenoidal-decomposition.md)
- [Anosov flow and hyperbolic cotangent splitting](../anosov-and-contact-flows/anosov-flow-and-hyperbolic-splitting.md)
- [Euclidean Radon transform](../../../harmonic-analysis/integral-transforms/radon-transform/euclidean-radon-transform.md)

## Proof depends on

None.

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, §§3.1, 6.1–6.4, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).
- V. A. Sharafutdinov, *Integral Geometry of Tensor Fields*, VSP, 1994, Chapters 1 and 4, [DOI: 10.1515/9783110900095](https://doi.org/10.1515/9783110900095).
- C. Guillarmou and T. Lefeuvre, *The marked length spectrum of Anosov manifolds*, Ann. of Math. (2) 190 (2019), no. 1, 321–344, §2, [DOI: 10.4007/annals.2019.190.1.6](https://doi.org/10.4007/annals.2019.190.1.6).

# Santaló's integral formula on unit tangent bundles

On any compact non-trapping smooth Riemannian manifold $(M, g)$ with strictly convex smooth boundary, integrating a function over $SM$ with respect to Liouville measure equals integrating its geodesic line integrals over the influx boundary $\partial_+ SM$ weighted by the inward normal cosine $g_x(v, \nu(x))$.

Let $(M, g)$ be a compact smooth Riemannian manifold of dimension $n \ge 2$ with strictly convex smooth boundary $\partial M$ and inward unit normal $\nu$. Assume $(M, g)$ is non-trapping (in particular, any simple manifold), so the forward exit time $\tau(x, v) < \infty$ is finite for every $(x, v) \in SM$. Write $d\Sigma$ for the Liouville volume measure on $SM$, $d\Sigma_\partial$ for the induced volume measure on $\partial SM$, and $\partial_+ SM = \{(x, v) \in \partial SM : g_x(v, \nu(x)) \ge 0\}$ for the influx boundary.

**Lemma (Santaló's formula).** For every $F \in L^1(SM, d\Sigma)$,

$$
\int_{SM} F(x, v)\,d\Sigma(x, v) = \int_{\partial_+ SM} \left( \int_0^{\tau(x, v)} F\bigl(\varphi_t(x, v)\bigr)\,dt \right) g_x(v, \nu(x))\,d\Sigma_\partial(x, v).
$$

In particular, integrating by parts along the geodesic flow for $u, w \in C^1(SM)$ with $u|_{\partial SM} = 0$ gives $(X u, w)_{L^2(SM)} = -(u, X w)_{L^2(SM)}$.

## Depends on

- [Simple Riemannian manifold](simple-riemannian-manifold.md)
- [Canonical contact structure on the unit tangent bundle](../anosov-and-contact-flows/canonical-contact-structure-on-unit-tangent-bundle.md)

## Proof depends on

- [Simple Riemannian manifold](simple-riemannian-manifold.md)
- [Contact and Reeb properties of the canonical Liouville form on $SM$](../anosov-and-contact-flows/geodesic-vector-field-is-reeb-field.md)

## Sources

- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, §3.6, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).

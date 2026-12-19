# Pointwise convective energy identity

**Lemma (Leray, Chapter III, §§17–18, pp. 220–221; pointwise identity in the cancellation displays).** Fix a spatial point $x\in\mathbb{R}^3$. Let $a=(a_1,a_2,a_3)$ be a vector and let $v=(v_1,v_2,v_3)$ be a vector field defined near $x$ with first partial derivatives at $x$. Write $|v|^2=\sum_{i=1}^3 v_i^2$ and let $\partial_k$ denote differentiation in the $k$th spatial coordinate. Then

$$
\sum_{i,k=1}^{3} a_k v_i(x)\,\partial_k v_i(x)
=\frac12\sum_{k=1}^{3}a_k\,\partial_k(|v|^2)(x).
$$

The scalar product rule gives $\partial_k(|v|^2)=2\sum_{i=1}^3 v_i\partial_k v_i$. Leray uses the identity with the velocity paired against its own convection in §17 and with $a=(u+v)(x)$ at a fixed time in §18, where $v$ is the difference of the two regular velocities $u+v$ and $u$. The identity is pointwise; the vanishing of the spatial integral is a separate step.

## Sources

- [J. Leray, Sur le mouvement d'un liquide visqueux emplissant l'espace, *Acta Math.* 63 (1934), 193–248](https://doi.org/10.1007/BF02547354), Chapter III, §17, p. 220, display immediately before (3.4); §18, p. 221, first cancellation display after the comparison energy balance.

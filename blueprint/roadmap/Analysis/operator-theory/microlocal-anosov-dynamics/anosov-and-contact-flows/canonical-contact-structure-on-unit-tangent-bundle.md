# Canonical contact structure on the unit tangent bundle

On the unit tangent bundle $SM$ of a smooth $n$-dimensional Riemannian manifold $(M, g)$ ($n \ge 2$), the Levi-Civita connection defines the Sasaki metric $G$ and the canonical Liouville one-form $\alpha_{(x,v)}(\xi) = g_x(v, d\pi_{(x,v)}(\xi))$.

Let $(M, g)$ be a smooth Riemannian manifold without boundary of dimension $n \ge 2$, with projection $\pi : SM \to M$ from the unit tangent bundle $SM = \{(x, v) \in TM : |v|_g = 1\}$ and Levi-Civita connection $\nabla$. For each $(x, v) \in SM$, write $d\pi_{(x,v)} : T_{(x,v)} SM \to T_x M$ for the differential of $\pi$ and $\mathcal{K}_{(x,v)} : T_{(x,v)} SM \to \{w \in T_x M : g_x(w, v) = 0\}$ for the Levi-Civita connection map (mapping the velocity at $0$ of a curve $t \mapsto (c(t), V(t))$ in $SM$ to its covariant derivative $D_t V(0)$). This defines the orthogonal horizontal–vertical splitting

$$
T_{(x,v)} SM = \mathcal{H}(x, v) \oplus \mathcal{V}(x, v), \qquad \mathcal{H}(x, v) = \ker \mathcal{K}_{(x,v)}, \qquad \mathcal{V}(x, v) = \ker d\pi_{(x,v)}.
$$

The **Sasaki metric** $G$ on $SM$ is defined by

$$
G_{(x,v)}(\xi, \eta) := g_x\bigl(d\pi_{(x,v)}(\xi),\, d\pi_{(x,v)}(\eta)\bigr) + g_x\bigl(\mathcal{K}_{(x,v)}(\xi),\, \mathcal{K}_{(x,v)}(\eta)\bigr).
$$

The **canonical Liouville one-form** $\alpha \in \Omega^1(SM)$ is defined by

$$
\alpha_{(x,v)}(\xi) := g_x\bigl(v,\, d\pi_{(x,v)}(\xi)\bigr) \qquad (\xi \in T_{(x,v)} SM).
$$

## Depends on

- [Unit tangent bundle of a Riemannian manifold](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/geodesic-flow/unit-tangent-bundle.md)
- [Fundamental theorem of Riemannian geometry (Levi-Civita)](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/levi-civita-connection/levi-civita-exists-unique.md)

## Proof depends on

None.

## Sources

- G. P. Paternain, *Geodesic Flows*, Progress in Mathematics 180, Birkhäuser, 1999, §1.3, [DOI: 10.1007/978-1-4612-1600-1](https://doi.org/10.1007/978-1-4612-1600-1).
- G. P. Paternain, M. Salo, and G. Uhlmann, *Geometric Inverse Problems: With Emphasis on Two Dimensions*, Cambridge University Press, 2023, §3.5, [DOI: 10.1017/9781009039901](https://doi.org/10.1017/9781009039901).

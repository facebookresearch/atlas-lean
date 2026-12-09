# Hamilton's Ricci flow equation

Hamilton's Ricci flow is the geometric evolution equation $\partial_t g(t) = -2\operatorname{Ric}(g(t))$ for a one-parameter family of Riemannian metrics on a smooth manifold, with self-similar solutions given by Ricci solitons.

Let $M$ be a smooth finite-dimensional manifold without boundary and let $I \subseteq \mathbb{R}$ be an interval. A smooth one-parameter family of Riemannian metrics $\{g(t)\}_{t \in I}$ on $M$ is a solution of **Hamilton's Ricci flow** if

$$\frac{\partial g}{\partial t}(t) = -2 \operatorname{Ric}(g(t)) \qquad \text{for all } t \in I.$$

When $M$ is closed of dimension $n \ge 2$, the **normalized Ricci flow** preserving total volume $\operatorname{Vol}(M, g(t))$ is

$$\frac{\partial \tilde g}{\partial \tilde t} = -2 \operatorname{Ric}(\tilde g) + \frac{2}{n}\overline{R}(\tilde g)\,\tilde g, \qquad \overline{R}(\tilde g) = \frac{\int_M R(\tilde g)\,dV_{\tilde g}}{\operatorname{Vol}(M, \tilde g)}.$$

The two flows are related by time-dependent constant rescaling of space and time. Gradient Ricci solitons $\operatorname{Ric}(g) + \nabla^2 f = c g$ generate self-similar solutions evolving by rescaling and pullback along the diffeomorphism flow of $\nabla f$.

## Depends on

- [Ricci curvature](../../curvature-of-riemannian-manifolds/ricci.md)
- [Scalar curvature](../../curvature-of-riemannian-manifolds/scalar-curvature.md)
- [Gradient Ricci soliton](../is-gradient-ricci-soliton.md)
- [Riemannian volume](../../riemannian-volume/riemannian-volume.md)

## Proof depends on

- [Ricci curvature](../../curvature-of-riemannian-manifolds/ricci.md)
- [Gradient Ricci soliton](../is-gradient-ricci-soliton.md)

## Sources

- R. S. Hamilton, [*Three-manifolds with positive Ricci curvature*](https://doi.org/10.4310/jdg/1214436922), J. Differential Geom. 17 (1982), 255–306, §§1–3.
- B. Chow and D. Knopf, [*The Ricci Flow: An Introduction*](https://doi.org/10.1090/surv/110), AMS, 2004, Ch. 1, §§1.1–1.2.

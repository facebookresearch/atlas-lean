# Reading the Gaussian curvature of a graph from its slopes

Let $f$ be smooth near the closure of a bounded smooth Jordan domain $D\subset\mathbb R^2$. Give its graph the upward unit normal and orient $\partial D$ with $D$ on the left. Write $q=\nabla f$ and $w(u,v)=\sqrt{1+u^2+v^2}$. The area factor of the graph is $w(q)$, and its Gaussian curvature times its induced area element is $\det D^2f\,dx\,dy/w(q)^3$. This is a **signed** density: a graph may have saddles or send several points to the same normal direction.

## Expansion

- On the plane of slopes, the one-form $\eta=(u\,dv-v\,du)/(w(w+1))$ is smooth even at the zero slope. In polar coordinates away from zero it is $(1-1/w)\,d\theta$, so $d\eta=du\wedge dv/w^3$ everywhere, by continuity at zero.
- Green’s theorem applied to $q^*\eta$ gives $\int_{\operatorname{graph}(f|_D)}K\,dA=\oint_{\partial D}q^*\eta$. This determines the total curvature from the boundary values of the gradient, without convexity, a globally injective normal map, or a sign condition on $K$.
- Suppose $f$ is constant on the boundary. In positive plane arclength $s$ let $\kappa_0$ be the signed curvature of the rim and let $\alpha$ be the angle between the upward graph normal and the upward vertical, so $\cos\alpha=1/w(q)$. The spatial rim is a translate of the plane curve; its signed geodesic curvature, measured towards $N\times T$ for unit tangent $T$ and upward normal $N$, is $\kappa_0\cos\alpha$.
- At such a rim the slope has the form $q=\lambda\nu$ for the outward unit plane normal $\nu$. Therefore $u\,dv-v\,du=\lambda^2\kappa_0\,ds$ along the slope path, also where $\lambda=0$. It follows that the total Gaussian curvature is $\oint_{\partial D}(1-\cos\alpha)\kappa_0\,ds$. If the inclination is constant this is $2\pi(1-\cos\alpha)$, since the signed turn of the positively oriented simple plane rim is $2\pi$. Replacing the signed curvature by its absolute value would not work for a nonconvex rim.
- For $f(x,y)=c(x^2+y^2-R^2)$ on a disc of radius $R>0$, the boundary slope has magnitude $2|c|R$. The total is $2\pi(1-1/\sqrt{1+4c^2R^2})$: direct integration of the density $4c^2/(1+4c^2r^2)^{3/2}$ over the plane disc gives the same value. The two signs of $c$ give the same Gaussian curvature.
- For a smooth convex $f$ on the whole plane with $|\nabla f|\leq m$, the total Gaussian curvature is at most $2\pi(1-1/\sqrt{1+m^2})$. The slope disc of radius $m$ maps to a spherical cap of that area under $(u,v)\mapsto(-u,-v,1)/w$. Inclusion in the cap alone does not control area counted with multiplicity. Where the Hessian has positive determinant it is positive definite; a repeated gradient there would force $f$ to be affine on a segment from that point, contradicting positive definiteness. The positive-curvature part therefore counts its normal image once, and the remaining part contributes zero to the integral. In particular the budget at slope $\sqrt3$ is $\pi$; this bounds the curvature of the **surface**, not the total bending of a curve on it.

## Depends on

- [The tangent restriction of the Hessian at a regular level](level-set-second-fundamental-form.md)
- [Green’s theorem with an oriented boundary](../../../Analysis/real-functions/multivariable-calculus/greens-theorem.md)
- [Signed turning of a simple oriented plane loop](../hopf-s-umlaufsatz/hopf-umlaufsatz.md)
- [Supporting affine functions for a differentiable convex function](../../../Analysis/convex-analysis-and-variations/first-order-conditions-for-convexity/add-fderiv-le-of-convex-on.md)

## Sources

- [Anton Petrunin and Sergio Zamora Barrera, *What is differential geometry?: curves and surfaces*, v7](https://arxiv.org/pdf/2012.11814v7), §17A, Exercise 17.3, p.140 and hint p.202 (the constant-inclination problem and comparison of boundary curvatures); Exercise 17.7, p.141 and hint p.202 (the bounded-slope application). The slope-plane primitive gives a direct derivation for **variable** inclination. The cap calculation isolates the surface integral used in the latter hint; it is not by itself the geodesic nonreturn theorem.
- [Frédéric Paulin, *Introduction topologique à la géométrie*, Orsay M1, 2025–26](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_GeometrieM1Orsay.pdf), §§8.2.2–4 and 8.4.2, pp.313–322 and 330–336, for the metric, normal derivative and curvature in a parametrisation. These are local ingredients, not a citation for the graph-disc boundary identity.

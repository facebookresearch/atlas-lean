# Epsilon-delta local min-max equilibrium

This page defines the approximate local equilibrium notion for constrained min-max optimization of a smooth objective over a polytope. It also covers the case where the radius $\delta$ is very small compared with the accuracy $\varepsilon$.

Let $f:[0,1]^{d_1}\times[0,1]^{d_2}\to\mathbb{R}$ be $G$-Lipschitz and $L$-smooth (gradient $L$-Lipschitz). Let a polytope be given by linear constraints $g(x,y)\le0$, and call a point feasible if it lies in this polytope. Here $\|\cdot\|$ is the Euclidean norm.

**Definition.** For $\varepsilon,\delta>0$ a feasible point $(x^*,y^*)$ is an **$(\varepsilon,\delta)$-local min-max equilibrium** if
$$
f(x^*,y^*)<f(x,y^*)+\varepsilon\ \ \text{for all feasible }(x,y^*)\text{ with }\|x-x^*\|\le\delta,
$$
$$
f(x^*,y^*)>f(x^*,y)-\varepsilon\ \ \text{for all feasible }(x^*,y)\text{ with }\|y-y^*\|\le\delta .
$$
The regime is **trivial** if $\delta<\varepsilon/G$, and then every feasible point qualifies.

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623. Definition def:math:localNash; trivial regime: caption of Figure fig:regimes.

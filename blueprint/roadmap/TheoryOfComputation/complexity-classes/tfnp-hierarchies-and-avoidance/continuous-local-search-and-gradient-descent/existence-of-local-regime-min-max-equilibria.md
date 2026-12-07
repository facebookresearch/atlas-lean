# Existence of local-regime min-max equilibria

This page asks whether a constrained smooth min-max problem over a polytope always has an approximate local min-max equilibrium when the radius $\delta$ is small compared with the accuracy $\varepsilon$ and the smoothness $L$.

Let $P\subseteq[0,1]^{d_1}\times[0,1]^{d_2}$ be a nonempty polytope given by linear constraints $g(x,y)\le0$, and call a point feasible if it lies in $P$. Let $f:[0,1]^{d_1}\times[0,1]^{d_2}\to\mathbb{R}$ be $G$-Lipschitz and $L$-smooth (gradient $L$-Lipschitz). Here $\|\cdot\|$ is the Euclidean norm. For $\varepsilon,\delta>0$ a feasible point $(x^*,y^*)$ is an $(\varepsilon,\delta)$-local min-max equilibrium if $f(x^*,y^*)<f(x,y^*)+\varepsilon$ for all feasible $(x,y^*)$ with $\|x-x^*\|\le\delta$, and $f(x^*,y^*)>f(x^*,y)-\varepsilon$ for all feasible $(x^*,y)$ with $\|y-y^*\|\le\delta$.

**Theorem.** The regime is **local** if $\delta<\sqrt{2\varepsilon/L}$, where such equilibria always exist: for every $\varepsilon>0$ and every $\delta$ with $0<\delta<\sqrt{2\varepsilon/L}$, $f$ has an $(\varepsilon,\delta)$-local min-max equilibrium in $P$.

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623. Theorem thm:localNashExistence.

# No existence guarantee in the global regime

This page asks whether a constrained smooth min-max problem always has an approximate local min-max equilibrium when the radius $\delta$ is as large as the whole feasible set.

Let $f:[0,1]^{d_1}\times[0,1]^{d_2}\to\mathbb{R}$ be $G$-Lipschitz and $L$-smooth (gradient $L$-Lipschitz). Let a polytope be given by linear constraints $g(x,y)\le0$. Call a point feasible if it lies in this polytope, and call the feasible set's diameter the largest distance between two feasible points. Here $\|\cdot\|$ is the Euclidean norm. For $\varepsilon,\delta>0$ a feasible point $(x^*,y^*)$ is an $(\varepsilon,\delta)$-local min-max equilibrium if $f(x^*,y^*)<f(x,y^*)+\varepsilon$ for all feasible $(x,y^*)$ with $\|x-x^*\|\le\delta$, and $f(x^*,y^*)>f(x^*,y)-\varepsilon$ for all feasible $(x^*,y)$ with $\|y-y^*\|\le\delta$.

**Theorem.** The regime is **global** if $\delta$ is comparable to the diameter of the feasible set, where existence is not guaranteed: in this regime an $(\varepsilon,\delta)$-local min-max equilibrium of $f$ need not exist.

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623. Section sec:localNash (NP-hardness results in the global regime).

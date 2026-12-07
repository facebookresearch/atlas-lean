# Local min-max is equivalent to GDA fixed points

This page compares two search problems for a constrained smooth min-max objective in the local regime. The first finds approximate local min-max equilibria. The second finds approximate fixed points of projected gradient descent-ascent.

Let $f:[0,1]^{d_1}\times[0,1]^{d_2}\to\mathbb{R}$ be $G$-Lipschitz and $L$-smooth (gradient $L$-Lipschitz). Let $K$ be the feasible polytope given by linear constraints $g(x,y)\le0$. Here $\|\cdot\|$ is the Euclidean norm. For $\varepsilon,\delta>0$ a point $(x^*,y^*)\in K$ is an $(\varepsilon,\delta)$-local min-max equilibrium if $f(x^*,y^*)<f(x,y^*)+\varepsilon$ for all $(x,y^*)\in K$ with $\|x-x^*\|\le\delta$, and $f(x^*,y^*)>f(x^*,y)-\varepsilon$ for all $(x^*,y)\in K$ with $\|y-y^*\|\le\delta$. The regime is local if $\delta<\sqrt{2\varepsilon/L}$.

Write $\Pi_C$ for Euclidean projection onto a convex set $C$. Write $K(y)=\{x:(x,y)\in K\}$ and $K(x)=\{y:(x,y)\in K\}$ for the slices of $K$. The projected gradient descent-ascent map is $F_{GDA}(x,y)=\bigl(\Pi_{K(y)}(x-\nabla_xf(x,y)),\,\Pi_{K(x)}(y+\nabla_yf(x,y))\bigr)$. A point $z\in K$ is an $\alpha$-approximate fixed point of $F_{GDA}$ if $\|z-F_{GDA}(z)\|<\alpha$. Two search problems are computationally equivalent if there are polynomial-time reductions from each one to the other.

**Theorem.** In the local regime, $(\varepsilon,\delta)$-local min-max equilibria are computationally equivalent to approximate fixed points of projected gradient descent-ascent, that is, to approximate fixed points of $F_{GDA}$.

## Sources

- Constantinos Daskalakis, Stratis Skoulakis and Manolis Zampetakis, "The Complexity of Constrained Min-Max Optimization", STOC (2021), arXiv:2009.09623. Theorem t:LocalMaxMin-GDA.

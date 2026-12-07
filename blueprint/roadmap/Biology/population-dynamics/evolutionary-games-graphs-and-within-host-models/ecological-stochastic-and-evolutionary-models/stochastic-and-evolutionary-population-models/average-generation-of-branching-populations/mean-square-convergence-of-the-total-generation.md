# Mean-square convergence of the total generation

This page is about the total generation $G(t)$ of a supercritical Bellman–Harris process. It asks whether $G(t)$, normalised by a constant times $t e^{\alpha t}$, has a random limit in mean square, and what the mean and variance of that limit are.

**Setting.** In a supercritical Bellman–Harris process, each individual lives for an independent lifetime $L$ (non-lattice distribution) and at death produces $N$ offspring, with $h = \mathbb{E}N > 1$ and $v = \mathbb{E}N(N-1) < \infty$. Let $Z(t)$ be the number of individuals alive at time $t$, $G(t)$ the sum of their generation numbers (the number of ancestors of each individual, summed), and $\alpha > 0$ the Malthusian parameter, $h\int_0^\infty e^{-\alpha u}\,d\mathbb{P}(L\le u) = 1$. Here $\mathbb{E}$ is expectation, $\operatorname{Var}$ is variance and $\mathbb{P}(L\le u)$ is the distribution function of $L$. Set

$$c = \frac{h-1}{h^2\alpha\int_0^\infty u e^{-\alpha u}\,d\mathbb{P}(L\le u)},\qquad \alpha' = \frac{1}{h^2\int_0^\infty u e^{-\alpha u}\,d\mathbb{P}(L\le u)} .$$

A random process $X(t)$ converges in $L^2$ to $X$ when $\mathbb{E}\big[(X(t)-X)^2\big] \to 0$ as $t\to\infty$.

**Theorem.** $\mathcal{W}_G(t) = G(t)/(c\,h\alpha'\,t e^{\alpha t})$ converges in $L^2$ to a nonnegative $\mathcal{W}_G$ with $\mathbb{E}\mathcal{W}_G = 1$ and

$$\operatorname{Var}(\mathcal{W}_G) = \frac{(v+h)\int_0^\infty e^{-2\alpha u}d\mathbb{P}(L\le u) - 1}{1 - h\int_0^\infty e^{-2\alpha u}d\mathbb{P}(L\le u)} > 0 .$$

## Expansion

The joint generating function of $(G(t), G(t+\tau), Z(t), Z(t+\tau))$ satisfies a renewal-type integral equation obtained by conditioning on the ancestor's lifetime. Second moments then solve renewal equations with the defective measure $h\,e^{-2\alpha u}\,d\mathbb P(L\le u)$, of total mass $h\int_0^\infty e^{-2\alpha u}\,d\mathbb P(L\le u)<1$, and a uniform-in-$\tau$ renewal theorem shows $\mathcal{W}_G(t)$ is Cauchy in $L^2$, giving the limit and its variance.

## Sources

- Gianfelice Meli, Tom S. Weber and Ken R. Duffy, "Sample path properties of the average generation of a Bellman–Harris process", Journal of Mathematical Biology 79 (2019), 673–704, <https://doi.org/10.1007/s00285-019-01373-0>; numbering as in arXiv:1807.07031: Theorem 2 (Section 3).

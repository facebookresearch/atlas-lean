# Almost-sure convergence of the total generation

This page is about the normalised total generation of a supercritical Bellman–Harris process. It asks when this quantity converges on almost every sample path, and not only in mean square, to the random limit of the normalised population size.

**Setting.** In a supercritical Bellman–Harris process, each individual lives for an independent lifetime $L$ (non-lattice distribution) and at death produces $N$ offspring, with $h = \mathbb{E}N > 1$ and $v = \mathbb{E}N(N-1) < \infty$. Let $Z(t)$ be the number of individuals alive at time $t$, $G(t)$ the sum of their generation numbers (the number of ancestors of each individual, summed), and $\alpha > 0$ the Malthusian parameter, $h\int_0^\infty e^{-\alpha u}\,d\mathbb{P}(L\le u) = 1$. Here $\mathbb{E}$ is expectation and $\mathbb{P}(L\le u)$ is the distribution function of $L$. Set

$$c = \frac{h-1}{h^2\alpha\int_0^\infty u e^{-\alpha u}\,d\mathbb{P}(L\le u)},\qquad \alpha' = \frac{1}{h^2\int_0^\infty u e^{-\alpha u}\,d\mathbb{P}(L\le u)} .$$

Then $Z(t)e^{-\alpha t} \to c\,\mathcal{W}_Z$ almost surely (with probability one) and in $L^2$ (in mean square), with $\mathbb{E}\mathcal{W}_Z = 1$. This defines $\mathcal{W}_Z$. Let $\mathcal{W}_G(t) = G(t)/(c\,h\alpha'\,t e^{\alpha t})$.

**Theorem.** If $\int_0^\infty \mathbb{E}\big[(\mathcal{W}_G(t) - \mathcal{W}_Z)^2\big]\,dt < \infty$, then $\mathcal{W}_G(t) \to \mathcal{W}_Z$ almost surely.

## Expansion

Almost-sure convergence follows from the integrability condition by a Borel–Cantelli argument on a grid plus control of fluctuations between grid points.

## Sources

- Gianfelice Meli, Tom S. Weber and Ken R. Duffy, "Sample path properties of the average generation of a Bellman–Harris process", Journal of Mathematical Biology 79 (2019), 673–704, <https://doi.org/10.1007/s00285-019-01373-0>; numbering as in arXiv:1807.07031: Theorem 4 (Section 3).

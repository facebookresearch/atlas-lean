# Almost-sure average generation inference

This page is about the average generation $G(t)/Z(t)$ of a supercritical Bellman–Harris process on single sample paths. It asks how fast the average generation grows, and whether it can be found from the fraction of individuals that still carry a neutral label that is lost for good with a small probability.

**Setting.** In a supercritical Bellman–Harris process, each individual lives for an independent lifetime $L$ (non-lattice distribution) and at death produces $N$ offspring, with $h = \mathbb{E}N > 1$ and $v = \mathbb{E}N(N-1) < \infty$. Let $Z(t)$ be the number of individuals alive at time $t$, $G(t)$ the sum of their generation numbers (the number of ancestors of each individual, summed), and $\alpha > 0$ the Malthusian parameter, $h\int_0^\infty e^{-\alpha u}\,d\mathbb{P}(L\le u) = 1$. Here $\mathbb{E}$ is expectation and $\mathbb{P}(L\le u)$ is the distribution function of $L$. Set

$$c = \frac{h-1}{h^2\alpha\int_0^\infty u e^{-\alpha u}\,d\mathbb{P}(L\le u)},\qquad \alpha' = \frac{1}{h^2\int_0^\infty u e^{-\alpha u}\,d\mathbb{P}(L\le u)} .$$

Then $Z(t)e^{-\alpha t} \to c\,\mathcal{W}_Z$ almost surely and in $L^2$ (in mean square), with $\mathbb{E}\mathcal{W}_Z = 1$. This defines $\mathcal{W}_Z$. Let $\mathcal{W}_G(t) = G(t)/(c\,h\alpha'\,t e^{\alpha t})$. "Almost surely" and "a.s." mean with probability one, and $\log$ is the natural logarithm.

For $p \in (0,1)$, the initial individual carries a neutral heritable label that each newborn loses irreversibly with probability $p$. $Z^+(t)$ counts individuals still carrying this label at time $t$. $\liminf_t Z^+(t)$ is the limit inferior of $Z^+(t)$ as $t\to\infty$, that is $\lim_{s\to\infty}\inf_{t\ge s} Z^+(t)$, the limit of the smallest value of $Z^+$ after time $s$. Because $Z^+(t)$ is a whole number, $\liminf_t Z^+(t) > 0$ means that from some time on at least one labelled individual is always alive.

**Theorem.** If $\int_0^\infty \mathbb{E}\big[(\mathcal{W}_G(t) - \mathcal{W}_Z)^2\big]\,dt < \infty$, if moreover $\mathbb{E}N^2 < \infty$, and assuming $\liminf_t Z^+(t) > 0$, then

$$\lim_{t\to\infty}\frac{G(t)}{t\,Z(t)} = h\alpha' = -\lim_{p\to0}\lim_{t\to\infty}\frac{1}{pt}\log\frac{Z^+(t)}{Z(t)}\quad\text{a.s.}$$

So the average generation grows linearly at rate $h\alpha'$ along almost every surviving path, and it can be read off from the decay of a one-way neutral label.

## Expansion

With label loss probability $p$, the labelled subpopulation is a Bellman–Harris process with mean offspring $h(1-p)$, whose Malthusian parameter is $\alpha - p\,h\alpha' + o(p)$.

## Sources

- Gianfelice Meli, Tom S. Weber and Ken R. Duffy, "Sample path properties of the average generation of a Bellman–Harris process", Journal of Mathematical Biology 79 (2019), 673–704, <https://doi.org/10.1007/s00285-019-01373-0>; numbering as in arXiv:1807.07031: Corollary 3 (Section 3).

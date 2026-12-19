# Masullo's crystalline site over a divided power base

**Definition (Masullo, Definition 6.1.1).** Let $S$ be a scheme with a quasi-coherent ideal $\mathcal I_0$ carrying divided powers $\eta$. Let $X$ be an $S$-scheme to which these divided powers extend on $\mathcal I_0\mathcal O_X$. An object of the crystalline site of $X$ over this base is a triple $(U,T,\delta)$, where $U$ is open in $X$, $U\hookrightarrow T$ is a closed immersion over $S$ with quasi-coherent ideal $\mathcal J$, and $\delta$ is a divided power structure on $\mathcal J$. It must satisfy two conditions:

- There is an open cover $(T_\alpha)$ of $T$ and, for each $\alpha$, an integer $n_\alpha\geq 1$ such that $n_\alpha!(\mathcal J|_{T_\alpha})^{[n_\alpha]}=0$, where the bracketed exponent denotes the divided power filtration. In particular, $U\hookrightarrow T$ is a homeomorphism on underlying spaces.
- The divided powers $\delta$ are compatible with $\eta$: there is a divided power structure on $\mathcal J+\mathcal I_0\mathcal O_T$ that restricts to $\delta$ on $\mathcal J$ and whose restriction to $\mathcal I_0\mathcal O_T$ extends the base divided powers $\eta$.

Morphisms are maps of thickenings over $X$ and $S$ respecting the divided powers. Coverings come from Zariski open covers of $T$. The resulting topos is denoted $(X/S)_{\mathrm{cris}}$; its structure sheaf $\mathcal O_{X/S}$ takes $(U,T,\delta)$ to $\Gamma(T,\mathcal O_T)$.

## Sources

- A. M. Masullo, [*Crystalline cohomology over general bases*](https://arxiv.org/abs/2011.11182v1), Definition 6.1.1, p. 29.

# Quasi-stationary allele distribution of a subcritical neutral multitype branching diffusion

**Model.** A neutral multitype branching diffusion $\mathbf X(t) = (X_1(t),\dots,X_d(t))$ on $\mathbb R_+^d$ has generator

$$\mathcal L = \frac12\sum_{i=1}^d x_i\partial_{x_i}^2 + \alpha\sum_{i=1}^d x_i\partial_{x_i} + \sum_{i,j=1}^d \gamma_{ji}x_j\partial_{x_i},$$

where $\alpha \in \mathbb R$ is the Malthusian growth parameter and $(\gamma_{ij})$ is an irreducible mutation rate matrix (nonnegative off-diagonal entries, rows summing to $0$). It is the diffusion limit of a Bienaymé–Galton–Watson process with offspring mean $\lambda \to 1$ in which each offspring of a type-$i$ parent has type $j$ with probability $r_{ij}$, with $\alpha = Y(0)\log\lambda/\sigma^2$ and $\gamma_{ij} = Y(0)(r_{ij} - \delta_{ij})/\sigma^2$. Write $\gamma_{ij} = \frac12\theta(P_{ij} - \delta_{ij})$ with an overall mutation rate $\theta > 0$ and a stochastic matrix $P$, irreducible as $(\gamma_{ij})$ is, and let $\pi = (\pi_1,\dots,\pi_d)$ be the stationary distribution of $P$ ($\pi_i \ge 0$, $\sum_i \pi_i = 1$, $\pi P = \pi$), the normalised stationary left eigenvector of $(\gamma_{ij})$. The diffusion starts at $\mathbf X(0) = \mathbf x_0 \in \mathbb R_+^d$ with $\sum_i x_{0i} = 1$, and the population survives at time $t$ when $\sum_i X_i(t) > 0$.

**Theorem (subcritical quasi-stationary law to first order in $\theta$).** Let $\alpha = -\tfrac12$, and let $\phi = (\phi_1,\dots,\phi_d)$ with $\phi_i > 0$ for all $i$. Suppose that, for each $\theta > 0$, the Laplace transform of $\mathbf X(t)$ given survival, $\mathbb E\big[e^{-\sum_i \phi_i X_i(t)} \mid \sum_i X_i(t) > 0\big]$, tends to a limit $\zeta(\phi)$ as $t \to \infty$. Then, as $\theta \to 0$ with $\theta > 0$,

$$\zeta(\phi) = \sum_{i=1}^d \frac{\pi_i}{1+\phi_i} - \theta\sum_{i,j=1}^d \pi_jP_{ji}(1+\phi_i)\Big(\frac{1}{1+\phi_j} - \frac{1}{1+\phi_i}\Big)^2\frac{\log(1+\phi_i)}{\phi_i} + o(\theta).$$

Burden and Griffiths presuppose this limit, the Laplace transform of the quasi-stationary distribution (the Yaglom limit of $\mathbf X(t)$ given survival), in their Lemma 1. The leading term is the Laplace transform of the mixture, with weights $\pi_i$, of the exponential laws of mean $1$ on the coordinate axes (their Remark 1). Any $\alpha < 0$ reduces to $\alpha = -\tfrac12$ by the substitutions $\phi \mapsto \phi/(2|\alpha|)$ and $\theta \mapsto \theta/(2|\alpha|)$ (their Section 5.1).

## Expansion

Because mutation is neutral, the total mass $\sum_i X_i$ is a single-type Feller diffusion, and only the type composition feels the mutation matrix. In the subcritical case surviving populations are young and small, so composition is far from equilibrium: one solves the first-order PDE for the Laplace transform of the quasi-stationary law perturbatively in $\theta$, the zeroth-order solution being a mixture of single-type exponential laws, and fixes the integration constants from the first moments of the quasi-stationary law.

## Sources

- Conrad J. Burden and Robert C. Griffiths, "The stationary and quasi-stationary properties of neutral multi-type branching process diffusions", *Stochastic Models* 39 (2023), 185–218, <https://doi.org/10.1080/15326349.2022.2083167>. Numbering as in the preprint arXiv:2107.13197v3, <https://arxiv.org/abs/2107.13197v3>: Section 2 (the model), and Lemma 1, Section 5.1, Theorem 1 and Remark 1 (Section 5).

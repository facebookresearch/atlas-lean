# Average dynamics of combined interaction graphs

**Setting.** A cellular system has continuous concentrations $\mathbf x \in \mathbb R^N$ of abundant species and discrete states $\sigma \in \Sigma$ of a few molecular machines (for example promoter or operator occupancy of genes); $\Sigma$ is often a product $\Sigma_1\times\cdots\times\Sigma_r$ of the machines' state spaces. In each discrete state the concentrations follow a deterministic vector field $f^{(\sigma)}(\mathbf x)$ (with its own deterministic interaction graph $\mathcal I_D$), while $\sigma$ jumps as a continuous-time Markov chain with generator $K(\mathbf x)$ whose rates depend on $\mathbf x$ (with interaction graph $\mathcal I_{MC}$ on $\Sigma$). The two scales are coupled through a master equation for the joint density.

**Average dynamics.** When the Markov chain is fast relative to the continuous dynamics (scaling parameter $\varepsilon \to 0$), the leading order of the $\varepsilon$-expansion of the joint density is a Liouville equation for a deterministic flow with vector field

$$\mathcal X[\mathbf x] = \sum_{\sigma\in\Sigma}\mu_\sigma(\mathbf x)\,f^{(\sigma)}(\mathbf x),$$

where $\mu(\mathbf x)$ is the invariant measure of the frozen chain $K(\mathbf x)$. The averaged interaction graph $\bar{\mathcal I}$ combines $\mathcal I_D$ and $\mathcal I_{MC}$.

**Propositions.**
1. *Long-time behaviour of the chain.* From any initial law $p_0$, $p(t) = p_0e^{Kt} \to \mu = \sum_l\theta_l\mu^{(l)}$, a convex combination of the stationary measures $\mu^{(l)}$ generating $\ker K$.
2. *Uniqueness.* If $\vec{\mathcal I}_{MC}$ is $\star$-connected (for any two states a directed path joins them in at least one direction, and there is at most one end-vertex), then $\operatorname{rank} K = |\Sigma| - 1$ and the invariant measure $\mu(\mathbf x)$, hence the average dynamics, is unique. Eigenvalues of $K$ are the eigenvalues of its diagonal blocks on the strongly connected components of $\mathcal I_{MC}$.
3. *Independent machines.* If the generator on $\Sigma_1\times\Sigma_2$ has the product form in which each machine's transition rates do not depend on the other's state, then the marginals $\mu_1, \mu_2$ of the joint invariant measure are invariant for the component chains $K_1, K_2$, and the machines act as independent subsystems.

Applied to gene regulation, this derives the macroscopic equations of feed-forward loops and genetic switches, together with the scalings under which they hold.

## Sources

- Markus Kirkilionis and Luca Sbano, "An averaging principle for combined interaction graphs: connectivity and applications to genetic switches", *Advances in Complex Systems* 13 (2010), 293–326, <https://doi.org/10.1142/s0219525910002669>. Preprint version: arXiv:0803.0635 (2008), Section 1 (eq. (2)), Theorem 2.1, Definitions 2.4–2.8, Propositions 2.1–2.2 (Section 2.2), eq. (16) and Proposition 3.1 (Section 3), <https://doi.org/10.48550/arXiv.0803.0635>.

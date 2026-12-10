# Random Lotka–Volterra: unique stable equilibrium

This page concerns large communities of $N$ species whose interactions follow a Lotka–Volterra model with a random interaction matrix of fixed strength. It asks when such a community has exactly one uninvadable equilibrium, and whether every trajectory that starts with all species present converges to it.

**Model.** $N$ species with abundances $x_i \ge 0$ follow

$$\frac{dx_i}{dt} = x_i\big(r_i - x_i + (\Gamma \boldsymbol x)_i\big), \qquad i = 1, \dots, N,$$

where $\boldsymbol x = (x_1, \dots, x_N)$, $r_i$ is the growth rate of species $i$, $\boldsymbol r = (r_1, \dots, r_N)$, $I$ is the $N \times N$ identity matrix, and $\Gamma$ is a random $N \times N$ interaction matrix in one of two models: (i.i.d.) $\Gamma_{ij} = A_{ij}/(\alpha_N\sqrt N)$ with i.i.d. centered unit-variance $A_{ij}$ whose law does not depend on $N$; (elliptic) $\Gamma_{ij} = A_{ij}/(\alpha_N\sqrt N) + \mu/N$, where the pairs $(A_{ij}, A_{ji})$ are i.i.d. with correlation $\xi \in [-1, 1]$. Here $\alpha_N > 0$ is a normalization that tunes the interaction strength, and $\mu \in \mathbb R$ is the mean interaction of the elliptic model. An equilibrium $\boldsymbol x^*$ is *uninvadable* if no absent species can grow, which is exactly the linear complementarity problem $\boldsymbol x^* \in \mathrm{LCP}(I - \Gamma, -\boldsymbol r)$:

$$x^*_i \ge 0, \qquad r_i - x^*_i + (\Gamma\boldsymbol x^*)_i \le 0, \qquad x^*_i\big(r_i - x^*_i + (\Gamma\boldsymbol x^*)_i\big) = 0 \quad \forall i.$$

We write $\boldsymbol x^* \ge 0$ when every component is nonnegative.

**Background (Takeuchi–Adachi).** If there is a diagonal matrix $\Delta$ with positive diagonal entries such that $\Delta(I - \Gamma) + (I - \Gamma)^{\mathsf T}\Delta$ is positive definite (where ${}^{\mathsf T}$ denotes the transpose), the LCP has a unique solution $\boldsymbol x^*$ and every trajectory started in $(0,\infty)^N$ converges to it.

**Theorem.** Let $\alpha_N = \alpha$ be fixed. If $\Gamma$ is i.i.d. with $\alpha > \sqrt2$, or elliptic with $\alpha > \sqrt{2(1 + \xi)}$ and $\mu < \tfrac12 + \tfrac12\sqrt{1 - \tfrac{2(1+\xi)}{\alpha^2}}$, then almost surely, for all large $N$, the LCP has a unique solution $\boldsymbol x^* \ge 0$, and it is globally stable: $\boldsymbol x(t) \to \boldsymbol x^*$ for every $\boldsymbol x(0) \in (0, \infty)^N$.

These conditions are sufficient conditions, not known to be sharp.

## Expansion

For $\alpha > \sqrt2$ the symmetric part of $I - \Gamma$ has smallest eigenvalue $1 - \sqrt2/\alpha > 0$ asymptotically, because the symmetrized i.i.d. matrix is a Wigner matrix with spectral edge $\sqrt2/\alpha$; the Takeuchi–Adachi criterion with $\Delta = I$ then applies, and in the elliptic case the edge moves to $\sqrt{2(1+\xi)}/\alpha$ while the rank-one mean shift $\mu$ must stay below the corresponding outlier threshold.

## Sources

- Imane Akjouj, Matthieu Barbier, Maxime Clenet, Walid Hachem, Mylène Maïda, François Massol, Jamal Najim and Viet Chi Tran, "Complex systems in ecology: a guided tour with large Lotka–Volterra models and random matrices", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 480 (2024), 20230284, <https://doi.org/10.1098/rspa.2023.0284>; numbering as in arXiv:2212.06136: Section 3, Theorem 3.3 (unique equilibrium and stability under uninvadability condition).

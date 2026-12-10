# Random Lotka–Volterra: feasibility threshold

This page concerns large random Lotka–Volterra communities in which all species have the same growth rate and the interaction strength normalization $\alpha_N$ grows with $N$. It asks how fast $\alpha_N$ must grow for the equilibrium to be feasible, that is, for all $N$ species to have positive abundance.

**Model.** $N$ species with abundances $x_i \ge 0$ follow

$$\frac{dx_i}{dt} = x_i\big(r_i - x_i + (\Gamma \boldsymbol x)_i\big), \qquad i = 1, \dots, N,$$

where $\boldsymbol x = (x_1, \dots, x_N)$, $r_i$ is the growth rate of species $i$, $\boldsymbol r = (r_1, \dots, r_N)$, $I$ is the $N \times N$ identity matrix, $\mathbf 1$ is the vector of $N$ ones, and $\Gamma$ is a random $N \times N$ interaction matrix in one of two models: (i.i.d.) $\Gamma_{ij} = A_{ij}/(\alpha_N\sqrt N)$ with i.i.d. centered unit-variance $A_{ij}$ whose law does not depend on $N$; (elliptic) $\Gamma_{ij} = A_{ij}/(\alpha_N\sqrt N) + \mu/N$, where the pairs $(A_{ij}, A_{ji})$ are i.i.d. with correlation $\xi \in [-1, 1]$. Here $\alpha_N > 0$ is a normalization that tunes the interaction strength, and $\mu \in \mathbb R$ is the mean interaction of the elliptic model. The equilibrium $\boldsymbol x^*$ is *feasible* when $\min_i x^*_i > 0$, so that all $N$ species coexist. $\mathbb P$ is the probability over the random matrix $\Gamma$, $\log$ is the natural logarithm, and limits are taken as $N \to \infty$.

**Theorem.** Let $\boldsymbol r = \mathbf 1$, $\alpha_N \to \infty$, $\alpha^*_N = \sqrt{2\log N}$, and in the elliptic case $\mu < 1$; let $\boldsymbol x^* = (I - \Gamma)^{-1}\mathbf 1$. If $\alpha_N \le (1-\varepsilon)\alpha^*_N$ for some $\varepsilon > 0$ then $\mathbb{P}(\min_i x^*_i > 0) \to 0$; if $\alpha_N \ge (1+\varepsilon)\alpha^*_N$ then $\mathbb{P}(\min_i x^*_i > 0) \to 1$.

**Remark.** That some species go extinct at fixed $\alpha_N = \alpha$ is a heuristic of Dougoud et al. reported in the source (each $x^*_i$ behaves like a Gaussian centered at $1$ with variance not depending on $N$), not a theorem.

## Expansion

For feasibility, $x^*_i \approx 1 + (\Gamma \mathbf 1)_i$ to first order, and the $N$ nearly Gaussian fluctuations of size $1/\alpha_N$ have minimum near $-\sqrt{2\log N}/\alpha_N$, so all abundances are positive exactly when $\alpha_N$ beats the Gaussian extreme-value scale.

## Sources

- Imane Akjouj, Matthieu Barbier, Maxime Clenet, Walid Hachem, Mylène Maïda, François Massol, Jamal Najim and Viet Chi Tran, "Complex systems in ecology: a guided tour with large Lotka–Volterra models and random matrices", Proceedings of the Royal Society A: Mathematical, Physical and Engineering Sciences 480 (2024), 20230284, <https://doi.org/10.1098/rspa.2023.0284>; numbering as in arXiv:2212.06136: Section 3.3 (unique feasible equilibrium), Theorem 3.4.

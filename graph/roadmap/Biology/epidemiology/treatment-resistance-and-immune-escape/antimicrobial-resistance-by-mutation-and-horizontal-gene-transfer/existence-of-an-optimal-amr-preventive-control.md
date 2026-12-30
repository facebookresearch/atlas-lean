# Existence of an optimal AMR preventive control

This page concerns time-dependent preventive measures against antimicrobial resistance. These are controls that reduce mutation and horizontal gene transfer in a population of sensitive and resistant bacteria. It asks whether a control schedule that minimizes a cost over a fixed time exists, and how such a schedule is characterized.

**Model.** Let $S(t)$ and $R(t)$ be the populations of sensitive and resistant bacteria. Their dynamics are

$$\frac{dS}{dt} = \beta_SS\Big(1 - \frac{S+R}{K}\Big) - (\bar\alpha\Lambda + \bar\gamma)S - (1-h_1(t))\bar q\Lambda S - (1-h_2(t))aRS,$$

$$\frac{dR}{dt} = \beta_RR\Big(1 - \frac{S+R}{K}\Big) + (1-h_1(t))\bar q\Lambda S + (1-h_2(t))aRS - \bar\gamma R.$$

All parameters are positive, and $\beta_R \le \beta_S$. The symbols are as follows:

- $K$ is the carrying capacity.
- $\beta_S, \beta_R$ are the growth rates.
- $\Lambda$ is the constant rate of antibiotic administration.
- $\bar\alpha$ is the elimination ratio of sensitive bacteria by antibiotics.
- $\bar\gamma$ is the elimination rate by the immune response.
- $\bar q$ is the mutation ratio of sensitive bacteria under antibiotics.
- $aR$ is the level of mobile genetic elements that carry resistance by horizontal gene transfer.
- $h_1, h_2$ are the efficacies of measures against mutation and against transfer.

With constant controls, the change of variables $x = S/K$, $y = R/K$, $\tau = aKt$ turns this system into the dimensionless model of the parent page. Fix a final time $T > 0$ and positive cost coefficients $c, w_1, w_2, b_1, b_2$, and let

$$J[h] = \int_0^T\big[cR + (w_1 + w_2h_1)h_1 + (b_1 + b_2h_2)h_2\big]\,dt.$$

Here $c$ weighs the resistant population, and $w_1, w_2$ and $b_1, b_2$ are the linear and quadratic costs of the two controls. The adjoint system belongs to the Hamiltonian $H$, which is the integrand of $J$ plus $\lambda_1\,dS/dt + \lambda_2\,dR/dt$. It reads $\dot\lambda_1 = -\partial H/\partial S$ and $\dot\lambda_2 = -\partial H/\partial R$, with $\lambda_1(T) = \lambda_2(T) = 0$.

**Theorem.** For the dimensional model in the sensitive and resistant populations $S, R$, started at a non-trivial equilibrium and with free end state, consider the problem: minimize $J[h]$ over measurable controls $h_1, h_2 : [0,T] \to [0,1]$. An optimal control exists and is characterized by Pontryagin's maximum principle with an explicit adjoint system.

## Sources

- Alissen Peterson, Jhoana P. Romero-Leiton, Pablo Aguirre, Kamal R. Acharya, Bouchra Nasri, "Assessing the impact of mutations and horizontal gene transfer on the AMR control: a mathematical model", arXiv (2023). Section 3 (dimensionless model, Lemma 1, thresholds), Theorem 4, Section 4. <https://doi.org/10.48550/arXiv.2302.02280>. Published version: Computational and Applied Mathematics 44(2) (2025), article 82, <https://doi.org/10.1007/s40314-024-03043-4>; the locator refers to the arXiv version.

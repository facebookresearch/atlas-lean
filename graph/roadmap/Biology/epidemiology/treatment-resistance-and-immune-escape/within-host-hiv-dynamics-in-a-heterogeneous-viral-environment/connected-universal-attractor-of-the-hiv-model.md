# Connected universal attractor of the HIV model

This page is about the long-time dynamics of a within-host HIV model on a periodic square, with diffusing virions and a supply of target cells that varies in space. It asks whether the evolution of the model has a universal attractor when the principal eigenvalue $\lambda_0$ of the linearized virus equation is positive.

**Model.** On the square $\Omega_\ell = (0,\ell)^2$ with periodic boundary conditions, target CD4 cells $T$, infected cells $I$ and diffusing virions $V$ satisfy

$$T_t = \alpha(x) - \gamma V T - \mu_T T, \qquad I_t = \gamma V T - \mu_I I, \qquad V_t = N\mu_I I - \mu_V V + d_V \Delta V,$$

where $\Delta$ is the Laplacian in $x$, the supply of target cells $\alpha(x) > 0$ varies in space (e.g. lymphoid tissue) and is piecewise continuous and $\ell$-periodic in each variable, $\gamma$ is the infection rate, $N$ the burst size, $\mu_T, \mu_I > 0$ the death rates of $T$ and $I$, $\mu_V > 0$ the clearance rate of $V$, and $d_V > 0$ the diffusion coefficient of the virions. The **heterogeneous reproductive ratio** is

$$R_0(x) = \frac{\gamma N \alpha(x)}{\mu_T \mu_V}.$$

Let $\lambda_0$ be the largest eigenvalue of the periodic operator $d_V \Delta + \mu_V (R_0(x) - 1)$, the linearization at $V \equiv 0$ of the steady-state equation

$$d_V \Delta V - \mu_V V = -\mu_T \mu_V R_0(x)\,\frac{V}{\gamma V + \mu_T}.$$

If $R_0$ is constant, $\lambda_0 = \mu_V(R_0 - 1)$.

**Phase space and semigroup.** Let $\|\alpha\|_\infty$ be the supremum of $\alpha$, let $M_1 = \|\alpha\|_\infty/\min\{\mu_T, \mu_I\}$ and $M_2 = N \mu_I M_1/\mu_V$, and let $\mathscr D = \{(x,y,z) \in \mathbb R^3 : 0 \le x + y \le M_1,\ 0 \le z \le M_2\}$. The phase space $\mathbf H$ is the set of triples $\mathbf u = (u_1, u_2, u_3)$ of square-integrable functions on $\Omega_\ell$ with $\mathbf u(x) \in \mathscr D$ for almost every $x \in \Omega_\ell$, with the distance of $(L^2)^3$. The source prints $M_2 = (M_1 N \mu_I/\mu_V)\|\alpha\|_\infty$ (Section 3.3, proof of Theorem 3.1 (iii), Step 3, (3.15)); its comparison step there, $D_t V \le \Delta V - \mu_V V + M_1 N \mu_I$, holds for the constant $M_2$ only when $\mu_V M_2 \ge N \mu_I M_1$, so the page uses $M_2 = N \mu_I M_1/\mu_V$. The evolution semigroup $\mathscr S(t)$, $t \ge 0$, maps an initial datum $(T, I, V) \in \mathbf H$ to the solution of the model at time $t$, which stays in $\mathbf H$. A universal attractor is a compact set $\mathcal A \subset \mathbf H$ with $\mathscr S(t)\mathcal A = \mathcal A$ for all $t \ge 0$ that attracts all the orbits: the distance from $\mathscr S(t)\mathbf u_0$ to $\mathcal A$ tends to $0$ as $t \to \infty$, uniformly for $\mathbf u_0$ in bounded subsets of $\mathbf H$. It is connected when it is a connected subset of $\mathbf H$. $W^{1,\infty}$ is the space of functions on $\Omega_\ell$ that are bounded and have bounded weak first derivatives.

**Theorem.** In the model above, for $\lambda_0 > 0$ and $\alpha \in W^{1,\infty}$ the evolution semigroup has a connected universal attractor (connected in $\mathbf H$).

## Sources

- C.-M. Brauner, Danaelle Jolly, Luca Lorenzi, Rodolphe Thiébaut, "Heterogeneous Viral Environment in a HIV Spatial Model", arXiv (2009). Sections 1–2 (model, $R_0(x)$, $\lambda_0$), Theorem 3.1 (iii). <https://doi.org/10.48550/arXiv.0905.2023>. Published version: Discrete and Continuous Dynamical Systems - B 15(3) (2011), 545–572, <https://doi.org/10.3934/dcdsb.2011.15.545>; the locator above refers to the arXiv version.

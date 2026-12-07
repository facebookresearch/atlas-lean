# Lipschitz stability and Landweber reconstruction of initial prostate tumour states

**Model.** On a bounded $C^2$ domain $\Omega \subset \mathbb{R}^N$, $N = 2,3$, a prostate tumour is described by a phase field $\phi$ ($\phi \approx 1$ tumour, $\phi \approx 0$ healthy tissue), a nutrient $\sigma$ and tissue prostate-specific antigen (PSA) $p$:

$$\begin{aligned}
\partial_t\phi &= \lambda\Delta\phi - F'(\phi) + m(\sigma)h'(\phi),\\
\partial_t\sigma &= \eta\Delta\sigma + S_h(1-\phi) + S_c\phi - \big(\gamma_h(1-\phi) + \gamma_c\phi\big)\sigma,\\
\partial_t p &= D\Delta p + \alpha_h(1-\phi) + \alpha_c\phi - \gamma_p p,
\end{aligned}$$

with $\phi = 0$, $\partial_n\sigma = \partial_n p = 0$ on $\partial\Omega$, double well $F(\phi) = M\phi^2(1-\phi)^2$, interpolation $h(\phi) = M\phi^2(3-2\phi)$, and nutrient-dependent net proliferation $m(\sigma) = m_{ref}\big(\frac{\rho+A}{2} + \frac{\rho-A}{\pi}\arctan\frac{\sigma-\sigma_l}{\sigma_r}\big)$. Serum PSA is $P_s = \int_\Omega p\,dx$. The **inverse problem** is to recover the initial state $\psi_0 = (\phi_0,\sigma_0,p_0)$ from a single measurement of $\mathcal{R}(\psi_0) = (\phi,\sigma,p)(T)$ at a later time $T$.

**Hypotheses and admissible data.** (A1) $\lambda,\eta,\gamma_h,\gamma_c,S_h,S_c,D,\gamma_p,\alpha_h,\alpha_c>0$; (A2) $F$ and $h$ are as above with $M>0$; (A3) $m$ is as above with $m_{ref},\rho,A,\sigma_l,\sigma_r>0$. Let $H=L^2(\Omega)$, $V_0=H^1_0(\Omega)$, $V=H^1(\Omega)$, $\mathbb H=H\times H\times H$ and $\mathbb V=V_0\times V\times V$. Given $\sigma_{\max},p_{\max}\in L^\infty(\Omega)$ and $\overline C>0$, the **admissible** initial data form the closed convex set

$$\mathcal I_{ad}=\big\{(\phi_0,\sigma_0,p_0)\in\mathbb V:\ 0\le\phi_0\le1,\ 0\le\sigma_0\le\sigma_{\max},\ 0\le p_0\le p_{\max},\ \|(\phi_0,\sigma_0,p_0)\|_{\mathbb V}\le\overline C\big\},$$

and the forward map $\mathcal R:\mathcal I_{ad}\to\mathbb H$, $\mathcal R(\psi_0)=(\phi,\sigma,p)(T)$, is well defined, Lipschitz, and continuously Fréchet differentiable with Lipschitz derivative (Lipschitz constant $C_0$) on an open set containing $\mathcal I_{ad}$. Let $M_\infty,M_1>0$ be the minimal constants with $\|(\phi,\sigma,p)\|_{C^0([0,T];\mathbb H)}\le M_\infty$ and $\|(\phi,\sigma,p)\|_{H^1(0,T;\mathbb H)}\le M_1$ for all solutions with data in $\mathcal I_{ad}$ (the source writes $M$ for $M_\infty$, the same letter as the amplitude in $F$ and $h$).

**Theorem.** Assume (A1)–(A3).

*(1)* (Conditional logarithmic stability) Let $\psi^1_0,\psi^2_0\in\mathcal I_{ad}$ and $\varepsilon=\|\mathcal R(\psi^1_0)-\mathcal R(\psi^2_0)\|_{\mathbb H}/M_\infty$. If

$$\varepsilon\le\exp\Big\{-\Big(\min\Big\{1,\frac{4\sqrt3\,M_\infty C_1^{3/2}}{9M_1}\Big\}\Big)^{-1}\Big\},$$

where $C_1=C_1(T)>0$ is the constant of a Hölder stability estimate, then

$$\|\psi^1_0-\psi^2_0\|^2_{\mathbb H}\le\frac{C_2}{\sqrt{|\log\varepsilon|}},\qquad C_2=\frac{2M_1M_\infty C_1^{1/2}}{\beta^{1/2}}+\frac{3M_1^2}{4\beta C_1},\quad \beta=\frac{\gamma}{e^{\gamma T}-1},$$

with $\gamma>0$ depending only on the parameters of the system.

*(2)* (Lipschitz stability on finite-dimensional sets) Let $\Lambda$ be a finite-dimensional subspace of $\mathbb V$ and $K\subseteq\Lambda$ compact. There is an explicit $C_s>0$ such that for all $\psi^1_0,\psi^2_0\in K\cap\mathcal I_{ad}$

$$\|\psi^1_0 - \psi^2_0\|_{\mathbb H} \le C_s\,\|\mathcal{R}(\psi^1_0) - \mathcal{R}(\psi^2_0)\|_{\mathbb H}.$$

*(3)* (Landweber convergence) Let $K=\{\mathbf u\in\Lambda:\|\mathbf u\|_{\mathbb V}\le\overline C\}$ and suppose $\mathcal{R}(\bar\psi_0) = \psi_{meas}$ for some $\bar\psi_0 \in K\cap\mathcal I_{ad}$. For the Landweber iteration $\psi^{j+1}_0 = \psi^j_0 - \mu\,\mathcal{R}'(\psi^j_0)^*\big[\vec\kappa\cdot(\mathcal{R}(\psi^j_0) - \psi_{meas})\big]$, with weights $\vec\kappa = (\kappa_1,\kappa_2,\kappa_3)\in\mathbb R^3$ on the three components and the adjoint of the Fréchet derivative computed through a backward adjoint system, there are $\rho > 0$, $0 < c < 1$ and $\mu^* > 0$, depending only on the parameters of the system, such that $\psi^0_0\in\mathbb H$, $\|\psi^0_0 - \bar\psi_0\|^2_{\mathbb H} \le \rho$ and $\mu|\vec\kappa| < \mu^*$ imply

$$\|\psi^j_0 - \bar\psi_0\|^2_{\mathbb H} \le \rho(1-c)^j \quad\text{for all } j,$$

so the iterates converge linearly to the true initial tumour state.

## Expansion

Backward reconstruction for a parabolic system is severely ill posed in general; Lipschitz stability is recovered by restricting the unknown to a finite-dimensional compact set, where it follows from the logarithmic estimate and a quantitative injectivity of the linearized forward map. The forward map is Fréchet differentiable with Lipschitz derivative, and the Fréchet derivative's adjoint is computed by solving a backward linear adjoint system driven by the weighted final-time misfit. Lipschitz stability of the inverse plus a Lipschitz derivative are exactly the hypotheses of a local linear-convergence result for Landweber iteration, which gives the rate $(1-c)^j$; an adaptive step size speeds up the reconstruction in simulations with isogeometric discretization and noisy data.

## Sources

- Elena Beretta, Cecilia Cavaterra, Matteo Fornoni, Guillermo Lorenzo and Elisabetta Rocca, "Iterative algorithms for the reconstruction of early states of prostate cancer growth", arXiv:2409.12844 (2024), Section 2, Section 3 (hypotheses A1–A3, the admissible set $\mathcal I_{ad}$ of (3.1), the bounds (3.10), Theorems 3.1 and 3.2) and Section 4 (the set $K$ of (4.1), Proposition 4.2, Theorem 4.5), <https://doi.org/10.48550/arXiv.2409.12844>.

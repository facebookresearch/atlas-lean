# Grote–Hynes Non-Markovian Barrier Transmission Theorem

For a reaction coordinate obeying a generalized Langevin equation at a parabolic barrier of frequency $\omega_b$, the transmission coefficient relative to transition-state theory is $\kappa=\lambda_r/\omega_b$, where the reactive frequency $\lambda_r$ is the largest positive root of $\lambda^2+\lambda\hat\zeta(\lambda)=\omega_b^2$.

Let the reaction coordinate $x$ (mass-weighted, unit mass) obey the generalized Langevin equation

$$
\ddot x(t)=-U'(x(t))-\int_0^t\zeta(t-s)\,\dot x(s)\,ds+\xi(t),
$$

where the memory kernel $\zeta:[0,\infty)\to[0,\infty)$ is continuous and integrable and its even extension is a positive-definite function, and $\xi$ is a stationary centred Gaussian force with $\mathbb{E}[\xi(t)\xi(s)]=k_BT\,\zeta(|t-s|)$ (second fluctuation–dissipation relation) at temperature $T>0$. Near the barrier top the potential is parabolic, $U(x)=E_b-\tfrac12\omega_b^2x^2$ with $\omega_b>0$. Let $\hat\zeta(\lambda)=\int_0^\infty e^{-\lambda t}\zeta(t)\,dt$ for $\lambda>0$. The function $g(\lambda)=\lambda^2+\lambda\hat\zeta(\lambda)-\omega_b^2$ is continuous on $(0,\infty)$ with $g(0^+)=-\omega_b^2 < 0$ and $g(\lambda)\to\infty$ as $\lambda\to\infty$, so it has positive roots; let $\lambda_r$ be the largest one. Assume $\lambda_r$ is a simple root and that every other zero of $s^2+s\hat\zeta(s)-\omega_b^2$ in the half-plane of positive real part has real part smaller than $\lambda_r$. Since $\hat\zeta\ge 0$, every positive root satisfies $\lambda\le\omega_b$, so $0 < \lambda_r\le\omega_b$.

Theorem. For the dynamics with the parabolic barrier, started from the equilibrium flux distribution on the dividing surface $x=0$, the long-time plateau value of the normalized reactive-flux correlation function (the transmission coefficient) is

$$
\kappa=\frac{\lambda_r}{\omega_b}\in(0,1],
$$

so that the rate is $k=\kappa\,k_{\mathrm{TST}}$, where $k_{\mathrm{TST}}$ is the one-dimensional transition-state rate. In the Markovian limit $\zeta(t)=2\gamma\,\delta(t)$, interpreted formally so that $\hat\zeta\equiv\gamma$, one obtains $\lambda_r=\sqrt{\gamma^2/4+\omega_b^2}-\gamma/2$, the Kramers moderate-to-strong friction transmission factor.

## Context

Grote–Hynes theory explains why solvent friction on fast barrier crossings is governed by the friction at the reactive frequency rather than its zero-frequency value, resolving large failures of the Markovian Kramers formula for reactions in liquids. It is the standard tool for interpreting solvent dynamical effects on rates.

## Depends on

None.

## Proof depends on

None.

## Expansion

Because the barrier is parabolic the equation is linear, and Laplace transformation expresses $x(t)$ through the response function $\Phi$ with $\hat\Phi(s)=1/(s^2+s\hat\zeta(s)-\omega_b^2)$, its derivative, and the convolution $\int_0^t\Phi(t-s)\xi(s)\,ds$; the dominance hypothesis gives $\Phi(t)\sim e^{\lambda_r t}/g'(\lambda_r)$ as $t\to\infty$. For a trajectory starting on $x=0$ with velocity $v_0$, the sign of $x(t)$ at long times is the sign of the Gaussian variable $v_0+\int_0^\infty e^{-\lambda_r s}\xi(s)\,ds$, whose noise variance is computed from the fluctuation–dissipation relation; averaging $v_0$ times the indicator of a positive sign over the flux distribution then yields $\kappa=\lambda_r/\omega_b$. Prerequisites are existence and uniqueness for linear Volterra integro-differential equations with stationary Gaussian forcing, Laplace inversion with the residue at a dominant simple pole, the variance identity linking the forcing integral to $\hat\zeta(\lambda_r)$, and Gaussian half-space integrals.

## Sources

- R. F. Grote and J. T. Hynes, The stable states picture of chemical reactions. II. Rate constants for condensed and gas phase reaction models, J. Chem. Phys. 73 (1980) 2715–2732. [doi:10.1063/1.440485](https://doi.org/10.1063/1.440485)

# Phase equations of the two-amplitude Josephson junction model

For two amplitudes coupled through a weak link with real coupling $K$, the linear amplitude equations are equivalent to equations for the densities and phases: the density moves from one side to the other at a rate proportional to the sine of the phase difference, and the phase difference advances at the energy difference over $\hbar$ when the densities agree.

**Theorem.** Let $\hbar>0$, $K\in\mathbb R$, $I\subseteq\mathbb R$ an interval and $U_1,U_2:I\to\mathbb R$ continuous. Let $\rho_1,\rho_2:I\to(0,\infty)$ and $\theta_1,\theta_2:I\to\mathbb R$ be continuously differentiable, $\psi_j=\sqrt{\rho_j}\,e^{i\theta_j}$ and $\delta=\theta_2-\theta_1$. Then

$$
i\hbar\,\dot\psi_1=U_1\psi_1+K\psi_2,\qquad i\hbar\,\dot\psi_2=U_2\psi_2+K\psi_1\qquad\text{on }I
$$

if and only if, on $I$,

$$
\dot\rho_1=\frac{2K}\hbar\sqrt{\rho_1\rho_2}\,\sin\delta,\qquad\dot\rho_2=-\frac{2K}\hbar\sqrt{\rho_1\rho_2}\,\sin\delta,
$$

$$
\dot\theta_1=-\frac{U_1}\hbar-\frac K\hbar\sqrt{\frac{\rho_2}{\rho_1}}\cos\delta,\qquad\dot\theta_2=-\frac{U_2}\hbar-\frac K\hbar\sqrt{\frac{\rho_1}{\rho_2}}\cos\delta .
$$

In that case $\rho_1+\rho_2$ is constant and

$$
\dot\delta=\frac{U_1-U_2}\hbar+\frac K\hbar\Big(\sqrt{\frac{\rho_2}{\rho_1}}-\sqrt{\frac{\rho_1}{\rho_2}}\Big)\cos\delta,
$$

so at every time with $\rho_1=\rho_2$, $\dot\delta=(U_1-U_2)/\hbar$.

This is Feynman's model of a Josephson junction, two superconductors joined by a thin insulating layer, with $U_1-U_2=qV$ for a voltage $V$ across it. He reads $\dot\rho_1$ as the current $J=J_0\sin\delta$, $J_0=\frac{2K}\hbar\sqrt{\rho_1\rho_2}$, and argues that the external circuit keeps the two densities equal, so $\dot\delta=qV/\hbar$; with a constant voltage $V_0$ the current then oscillates as $\sin(\delta_0+qV_0t/\hbar)$, at the frequency $qV_0/(2\pi\hbar)$. The supply of carriers by the circuit is an assumption outside the two equations, which by themselves keep $\rho_1+\rho_2$ fixed and, when $K\ne0$, give $\dot\rho_1\ne0$ at every time with $\sin\delta\ne0$, so they do not keep $\rho_1=\rho_2$ on any interval where $\sin\delta\ne0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Substitute $\psi_1=\sqrt{\rho_1}e^{i\theta_1}$: $i\hbar\dot\psi_1=e^{i\theta_1}\big(i\hbar\dot\rho_1/(2\sqrt{\rho_1})-\hbar\dot\theta_1\sqrt{\rho_1}\big)$, and the right side divided by $e^{i\theta_1}$ is $U_1\sqrt{\rho_1}+K\sqrt{\rho_2}(\cos\delta+i\sin\delta)$. Since $\rho_1,\theta_1,U_1,K$ are real, equality of the imaginary parts is the equation for $\dot\rho_1$ and of the real parts, divided by $-\hbar\sqrt{\rho_1}$, the one for $\dot\theta_1$. The second amplitude gives the same with $\delta$ replaced by $-\delta$. Each step is reversible because $e^{i\theta_j}\ne0$ and $\rho_j>0$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Section 21-9 ([official online edition](https://www.feynmanlectures.caltech.edu/III_21.html#Ch21-S9)); the source writes the two coupled amplitude equations of a junction, derives the density and phase equations in its Eqs. (21.42) and (21.43), and obtains the current-phase and voltage-phase relations.

# Evans function of the homoclinic FitzHugh–Nagumo pulse

Use the homoclinic pulse $\phi$ and its speed $c$ on $\mathbb R$. Fix $0<\omega<\epsilon\gamma$ and let $z\in\mathbb C$ satisfy $\operatorname{Re}z>-\omega$. For $b\in\mathbb R$ put

$$
A_b(z)=\begin{pmatrix}-c&-f'(b)+z&1\\1&0&0\\0&-\epsilon/c&(\epsilon\gamma+z)/c\end{pmatrix}.
$$

Write $\mu_z$ for the unique eigenvalue of $A_0(z)$ with negative real part. Let $U_z$ be the eigenvector of $A_0(z)$ for $\mu_z$ with second entry $1$, and $V_z$ the eigenvector of $A_0(z)^\top$ for $\mu_z$ with first entry $1$. Choose the solutions $u_z,v_z:\mathbb R\to\mathbb C^3$ of

$$
u_z'=A_{\phi_1(y)}(z)u_z,\qquad v_z'=-A_{\phi_1(y)}(z)^\top v_z
$$

with the normalizations $\lim_{y\to+\infty}e^{-\mu_z y}u_z(y)=U_z$ and $\lim_{y\to-\infty}e^{\mu_z y}v_z(y)=V_z$. The Evans function with these normalizations is $\Delta(z)=v_z(0)^\top u_z(0)$, where $\top$ denotes transpose without complex conjugation.

## Depends on

- [Existence of travelling pulses for the FitzHugh–Nagumo equations](existence-of-travelling-pulse-solutions-of-the-fitzhugh-nagumo-equatio.md)
- [Moving-frame linearization at a FitzHugh–Nagumo pulse](fitzhugh-nagumo-pulse-linearization.md)

## Proof depends on

None.

## Sources

- G. Arioli and H. Koch, Existence and stability of traveling pulse solutions of the FitzHugh–Nagumo equation, Nonlinear Analysis 113 (2015), 51–70, doi:10.1016/j.na.2014.09.023, Section 4.3, Eqs. (4.34)–(4.40) and the definition in Theorem 4.6; Section 5.2, Eq. (5.3).

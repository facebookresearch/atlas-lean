# Rotating-frame Bloch equations and free-precession relaxation

Transforming the Bloch equations into a coordinate frame rotating clockwise about the static field axis removes the rapid Larmor carrier precession and yields an explicit closed-form exponential solution during free relaxation.

**Theorem.** Let $\mathbf{M}(t)$ solve the [Bloch equations](bloch-equations.md) with $\mathbf{B}(t) = B_0 \mathbf{e}_z + \mathbf{B}_1(t)$, where $B_0 \in \mathbb{R}$ is static and $\mathbf{B}_1(t)$ is continuous. Fix a frame frequency $\omega \in \mathbb{R}$ and let $R_z(\omega t) \in SO(3)$ be the right-handed counterclockwise rotation about $+\mathbf{e}_z$ by angle $\omega t$:

$$R_z(\omega t) = \begin{pmatrix} \cos(\omega t) & -\sin(\omega t) & 0 \\ \sin(\omega t) & \cos(\omega t) & 0 \\ 0 & 0 & 1 \end{pmatrix},$$

so that $\tilde{\mathbf{M}}(t) = R_z(\omega t)\mathbf{M}(t)$ and $\tilde{\mathbf{B}}_1(t) = R_z(\omega t)\mathbf{B}_1(t)$ give the coordinates of $\mathbf{M}$ and $\mathbf{B}_1$ in the frame rotating clockwise about $+\mathbf{e}_z$ at angular rate $\omega$.

**1. (Rotating-frame ODE.)** $\tilde{\mathbf{M}}(t)$ satisfies the Bloch equation with effective field $\mathbf{B}_{\mathrm{eff}}(t)$ equal to $\tilde{\mathbf{B}}_1(t) + (B_0 - \omega / \gamma)\mathbf{e}_z$:

$$\frac{d\tilde{\mathbf{M}}}{dt} = \gamma\,\tilde{\mathbf{M}} \times \mathbf{B}_{\mathrm{eff}}(t) - \frac{\tilde{M}_x \mathbf{e}_x + \tilde{M}_y \mathbf{e}_y}{T_2} - \frac{\tilde{M}_z - M_0}{T_1}\mathbf{e}_z.$$

**2. (Free-precession closed form.)** Setting $\mathbf{B}_1 \equiv 0$ and $\omega = \omega_0 = \gamma B_0$ (on-resonance rotating frame), the complex transverse magnetization $\tilde{M}_\perp(t) = \tilde{M}_x(t) + i\tilde{M}_y(t)$ and longitudinal component $M_z(t)$ evolve independently for all $t \ge 0$ as

$$\tilde{M}_\perp(t) = \tilde{M}_\perp(0)\,e^{-t / T_2}, \qquad M_z(t) = M_0 + \bigl(M_z(0) - M_0\bigr)e^{-t / T_1}.$$

**Proof sketch.** Differentiating $R_z(\omega t)$ gives $\dot{R}_z(\omega t) v = \omega\,\mathbf{e}_z \times (R_z(\omega t) v)$ for every $v \in \mathbb{R}^3$. Differentiating $\tilde{\mathbf{M}}(t) = R_z(\omega t)\mathbf{M}(t)$ and using $SO(3)$ cross-product equivariance of $R_z(\omega t)$ (which fixes $\mathbf{e}_z$ and preserves transverse relaxation) adds the Coriolis term

$$+\omega\,\mathbf{e}_z \times \tilde{\mathbf{M}} = \gamma\,\tilde{\mathbf{M}} \times \Bigl(-\frac{\omega}{\gamma}\mathbf{e}_z\Bigr)$$

to the rotated precession term $\gamma\,\tilde{\mathbf{M}} \times \tilde{\mathbf{B}}$, giving the stated effective field $\mathbf{B}_{\mathrm{eff}}(t)$ and proving (1). When $\mathbf{B}_1 \equiv 0$ and $\omega = \gamma B_0$, $\mathbf{B}_{\mathrm{eff}} \equiv 0$, so the system decouples into three scalar constant-coefficient linear ODEs whose unique solutions give (2).

## Depends on

- [Bloch equations of nuclear magnetization](bloch-equations.md)

## Proof depends on

- [Bloch equations of nuclear magnetization](bloch-equations.md)

## Sources

- Z.-P. Liang and P. C. Lauterbur, *Principles of Magnetic Resonance Imaging: A Signal Processing Perspective*, IEEE Press / Wiley (2000), Chapter 3 (rotating-frame Bloch equations and free-precession relaxation), <https://doi.org/10.1109/9780470545652>.
- E. M. Haacke, R. W. Brown, M. R. Thompson, and R. Venkatesan, *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, Wiley-Liss (1999), Chapter 4, <https://www.wiley.com/en-us/Magnetic+Resonance+Imaging%3A+Physical+Principles+and+Sequence+Design-p-9780471351283>.

# Bloch equations of nuclear magnetization

The phenomenological Bloch equations describe the macroscopic evolution of a nuclear spin magnetization vector under Larmor precession in an external magnetic field together with longitudinal ($T_1$) and transverse ($T_2$) relaxation.

**Definition.** Fix a nonzero gyromagnetic ratio $\gamma \in \mathbb{R} \setminus \{0\}$, equilibrium longitudinal magnetization $M_0 \ge 0$, relaxation times $T_1 > 0$ and $T_2 > 0$, and a continuous time-dependent magnetic field $\mathbf{B} : [0, \infty) \to \mathbb{R}^3$ whose static component lies along the unit vector $\mathbf{e}_z = (0, 0, 1)^\mathsf{T}$. The **Bloch equations** for the magnetization vector $\mathbf{M}(t) = (M_x(t), M_y(t), M_z(t))^\mathsf{T} \in \mathbb{R}^3$ are the time-varying affine ordinary differential system

$$\frac{d\mathbf{M}}{dt}(t) = \gamma\,\mathbf{M}(t) \times \mathbf{B}(t) - \frac{M_x(t)\,\mathbf{e}_x + M_y(t)\,\mathbf{e}_y}{T_2} - \frac{M_z(t) - M_0}{T_1}\,\mathbf{e}_z.$$

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Bloch, "Nuclear induction", *Physical Review* 70(7–8) (1946), 460–474 (macroscopic precession and longitudinal/transverse relaxation equations), <https://doi.org/10.1103/PhysRev.70.460>.
- Z.-P. Liang and P. C. Lauterbur, *Principles of Magnetic Resonance Imaging: A Signal Processing Perspective*, IEEE Press / Wiley (2000), Chapter 3 (laboratory-frame Bloch equation), <https://doi.org/10.1109/9780470545652>.

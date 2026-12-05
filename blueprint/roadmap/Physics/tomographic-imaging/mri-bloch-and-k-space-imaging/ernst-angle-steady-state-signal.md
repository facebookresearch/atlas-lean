# Ernst angle maximizing spoiled steady-state MRI signal

Under periodic instantaneous radio-frequency excitation pulses of flip angle $\alpha$ with repetition time $T_R$ and complete transverse spoiling, the steady-state transverse MRI signal is uniquely maximized at the Ernst angle $\cos\alpha_E = e^{-T_R / T_1}$.

**Theorem.** Consider a spin ensemble with $M_0 > 0$ and $T_1 > 0$ subjected to instantaneous on-resonance RF rotations by flip angle $\alpha \in (0, \pi)$ every repetition time $T_R > 0$, followed by free longitudinal relaxation from the [rotating-frame Bloch equations](rotating-frame-bloch-equations.md) and complete transverse spoiling before the next pulse. Put $E_1 = e^{-T_R / T_1} \in (0, 1)$.

**1. (Steady-state magnetization.)** The pre-pulse longitudinal magnetization $M_z^-$ satisfies the affine fixed-point equation $M_z^- = M_0 (1 - E_1) + E_1 (M_z^- \cos\alpha)$, which has the unique solution

$$M_z^{\mathrm{ss}}(\alpha) = M_0\,\frac{1 - E_1}{1 - E_1 \cos\alpha} > 0,$$

yielding post-pulse transverse signal amplitude

$$S(\alpha) = M_z^{\mathrm{ss}}(\alpha)\,\sin\alpha = M_0\,\frac{(1 - E_1)\sin\alpha}{1 - E_1 \cos\alpha}.$$

**2. (Ernst optimality.)** On $(0, \pi)$, $S(\alpha)$ attains a unique global maximum at the **Ernst angle** $\alpha_E = \arccos(E_1) \in (0, \pi/2)$, with maximum signal

$$S(\alpha_E) = M_0\,\sqrt{\frac{1 - E_1}{1 + E_1}}.$$

**Proof sketch.** Since $E_1 \in (0, 1)$ and $|\cos\alpha| < 1$, the denominator $1 - E_1 \cos\alpha$ is strictly positive, so the linear fixed-point equation solves uniquely to $M_z^{\mathrm{ss}}(\alpha)$. Differentiating $S(\alpha)$ gives

$$S'(\alpha) = M_0\,\frac{(1 - E_1)(\cos\alpha - E_1)}{(1 - E_1 \cos\alpha)^2}.$$

Because $M_0 > 0$ and $1 - E_1 > 0$, the sign of $S'(\alpha)$ equals the sign of $\cos\alpha - E_1$: strictly positive on $(0, \alpha_E)$, zero at $\alpha_E = \arccos(E_1)$, and strictly negative on $(\alpha_E, \pi)$. Substituting $\cos\alpha_E = E_1$ and $\sin\alpha_E = \sqrt{1 - E_1^2}$ simplifies $S(\alpha_E)$ to $M_0 \sqrt{(1 - E_1)/(1 + E_1)}$.

## Depends on

- [Rotating-frame Bloch equations and free-precession relaxation](rotating-frame-bloch-equations.md)

## Proof depends on

- [Rotating-frame Bloch equations and free-precession relaxation](rotating-frame-bloch-equations.md)

## Sources

- R. R. Ernst and W. A. Anderson, "Application of Fourier transform spectroscopy to magnetic resonance", *Review of Scientific Instruments* 37(1) (1966), 93–102 (optimal pulse flip angle $\cos\alpha = e^{-T/T_1}$), <https://doi.org/10.1063/1.1719961>.
- E. M. Haacke, R. W. Brown, M. R. Thompson, and R. Venkatesan, *Magnetic Resonance Imaging: Physical Principles and Sequence Design*, Wiley-Liss (1999), Chapter 18 (spoiled steady-state signal and Ernst angle), <https://www.wiley.com/en-us/Magnetic+Resonance+Imaging%3A+Physical+Principles+and+Sequence+Design-p-9780471351283>.

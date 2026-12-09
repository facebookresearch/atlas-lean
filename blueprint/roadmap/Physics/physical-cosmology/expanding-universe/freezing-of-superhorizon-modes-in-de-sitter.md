# Freezing of superhorizon modes in de Sitter space

A massless scalar field in de Sitter space behaves, mode by mode, like a damped oscillator whose frequency `$k/a$` redshifts below the friction rate. The Bunch–Davies mode has `$|\varphi_k|^2 = H^2(1 + k^2\tau^2)/(2k^3)$`, which freezes at `$H^2/(2k^3)$` in the superhorizon limit `$k/(aH)\to0$`, giving the scale-invariant spectrum `$(H/2\pi)^2$`.

Let `$H > 0$` and consider the spatially flat de Sitter scale factor `$a(\tau) = -1/(H\tau)$` in conformal time `$\tau \in (-\infty, 0)$`, equivalently `$a = e^{Ht}$` in cosmic time, with `$\tau(t)=-e^{-Ht}/H$`. Classical mode functions are complex-valued and twice continuously differentiable in conformal time on `$(-\infty,0)$`; derivatives are taken with respect to the real time argument. For a massless, minimally coupled scalar field, a Fourier mode of comoving wavenumber `$k > 0$` obeys the cosmic-time equation `$\ddot\varphi_k + 3H\dot\varphi_k + (k^2/a^2)\varphi_k = 0$` if and only if its rescaled mode `$u_k = a\varphi_k$` obeys, in conformal time,

$$
u_k'' + \Big(k^2 - \frac{2}{\tau^2}\Big) u_k = 0 .
$$

1. Every classical solution on `$(-\infty,0)$` is `$u_k(\tau) = A\, e^{-ik\tau}\big(1 - \tfrac{i}{k\tau}\big) + B\, e^{ik\tau}\big(1 + \tfrac{i}{k\tau}\big)$` for unique `$A, B \in \mathbb{C}$`. Conversely, every expression of this form is a classical solution. Equalities and uniqueness concern only `$\tau<0$`; values outside this domain are irrelevant.
2. There is exactly one solution on `$(-\infty,0)$` with the canonical normalization `$u_k \overline{u_k}' - \overline{u_k} u_k' = i$` that is asymptotic to `$e^{-ik\tau}/\sqrt{2k}$` as `$\tau \to -\infty$` (the Bunch–Davies mode), where asymptotic means that the ratio to this plane wave tends to `$1$`: `$A = 1/\sqrt{2k}$`, `$B = 0$`.
3. For the Bunch–Davies mode, with `$\varphi_k=u_k/a$`, `$|\varphi_k(\tau)|^2 = \dfrac{H^2}{2k^3}\big(1 + k^2\tau^2\big)$`. As `$\tau \to 0^-$`, interpreted as a limit through negative conformal times, it tends to `$H^2/(2k^3)$`. The superhorizon limit `$k/a \ll H$` means `$k/(aH)=-k\tau\to0$` through positive values. The dimensionless power `$\Delta^2(k) = k^3|\varphi_k|^2/(2\pi^2)$` tends, in the same left-hand limit, to `$(H/2\pi)^2$`, independent of `$k$`.

## Expansion

Part 1: substituting $u = e^{-ik\tau}(1 - i/(k\tau))$ verifies the equation, its complex conjugate is the second solution, and the two are independent since their Wronskian is a nonzero constant. Part 2: the Wronskian of $A$ times the first solution plus $B$ times the second equals $2ik(|A|^2 - |B|^2)$, and the asymptotic condition forces $B = 0$ and $A = 1/\sqrt{2k}$ up to a phase, fixed by the stated asymptotics. Part 3: $|u_k|^2 = (1 + 1/(k^2\tau^2))/(2k)$ and $\varphi_k = -H\tau\, u_k$. The change of variables between cosmic and conformal time, with $d\tau = dt/a$, links the damped-oscillator form to the conformal form. Subgoals: the explicit solution of the mode equation, the Wronskian identity, and the limit. A refining page would add the quantization and the slow-roll corrections that make the spectrum slightly tilted, using [slow-roll scalar field cosmology](slow-roll-scalar-field-cosmology.md).

## Sources

- D. Baumann, "TASI Lectures on Inflation", [arXiv:0907.5424v2](https://arxiv.org/abs/0907.5424v2), §12.2, Eqs. (189) (the normalization) and (192)–(200) (the Bunch–Davies condition, the de Sitter mode equation and its solutions, the unique mode function, $|v_k|^2/a^2 = H^2(1 + k^2\tau^2)/(2k^3)$ and the limit $(H/2\pi)^2$).
- T. S. Bunch and P. C. W. Davies, "Quantum field theory in de Sitter space: renormalization by point-splitting", *Proceedings of the Royal Society of London A* 360 (1978), 117–134. [doi:10.1098/rspa.1978.0060](https://doi.org/10.1098/rspa.1978.0060)
- L. Susskind, The Theoretical Minimum, Cosmology (Winter 2013), lecture 10, "Inhomogeneities and quantum fluctuations" (the damped oscillator model of a mode in an expanding universe). [lecture page](https://theoreticalminimum.com/courses/cosmology/2013/winter/lecture-10)

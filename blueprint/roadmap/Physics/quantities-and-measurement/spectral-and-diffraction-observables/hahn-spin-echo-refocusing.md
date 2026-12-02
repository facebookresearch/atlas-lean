# Hahn spin echo refocuses static dephasing

After an ideal $\pi/2$ pulse at time $0$ and an ideal $\pi$ pulse at time $\tau$, every spin precessing at a static detuning returns to its initial transverse phase at time $2\tau$, so the ensemble signal recovers full amplitude however broad the distribution of detunings.

Work in the frame rotating at the reference frequency. An ensemble of spins has static detunings $\delta \in \mathbb R$ distributed according to a probability measure $\mu$; relaxation is neglected. After an ideal instantaneous $\pi/2$ pulse at time $0$, each spin's transverse magnetization, written as a complex number of modulus $1$, is $e^{i\delta t}$ for $0 \le t < \tau$. An ideal instantaneous $\pi$ pulse about the in-plane axis at time $\tau > 0$ maps each transverse value $z$ to its complex conjugate $\bar z$, after which free precession resumes. The normalized signal is the ensemble average $S(t) = \int m_\delta(t)\,d\mu(\delta)$ of the spin values $m_\delta(t)$.

**Theorem.**

1. For $t \ge \tau$, $m_\delta(t) = e^{i\delta(t - 2\tau)}$ for every $\delta$; in particular $m_\delta(2\tau) = 1$.
2. Hence $S(2\tau) = 1$ for every probability measure $\mu$, while the free-induction signal before the $\pi$ pulse is $S(t) = \hat\mu(t) = \int e^{i\delta t}\,d\mu(\delta)$ for $0 \le t < \tau$.
3. For $t \ge \tau$, $S(t) = \hat\mu(t - 2\tau)$, so $|S(2\tau + s)| = |S(2\tau - s)| = |\hat\mu(s)|$ for $0 \le s \le \tau$: the echo is symmetric about $2\tau$ and has the shape of the free-induction decay.
4. If each spin's transverse amplitude also decays by the factor $e^{-t/T_2}$ with $T_2 > 0$, then $|S(2\tau)| = e^{-2\tau/T_2}$; measuring the echo amplitude at several $\tau$ determines $T_2$ free of the static broadening.

Static means each detuning is constant in time; diffusion through field gradients or fluctuating fields are outside this statement.

## Depends on

None.

## Proof depends on

None.

## Expansion

Just before the $\pi$ pulse a spin's value is $e^{i\delta\tau}$; conjugation gives $e^{-i\delta\tau}$, and further precession for time $t - \tau$ multiplies by $e^{i\delta(t - \tau)}$, which gives part 1. Integrating against $\mu$ gives parts 2 and 3, and $|\hat\mu(-s)| = |\overline{\hat\mu(s)}|$ gives the symmetry. With relaxation each value carries the extra factor $e^{-t/T_2}$, which pulses do not change.

## Sources

- MIT Department of Physics, *Pulsed Nuclear Magnetic Resonance: Spin Echoes* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp12/), Section II.5 and Fig. 2 (the echo at time $2\tau$).
- E. L. Hahn, *Spin echoes*, Physical Review 80(4), 580–594 (1950), [doi:10.1103/PhysRev.80.580](https://doi.org/10.1103/PhysRev.80.580).
- University of Oxford, Department of Physics, Physics Practical Course, *Lab Scripts* listing, [practical course page](https://www-teaching.physics.ox.ac.uk/practical_course/scripts/): SS14, pulsed nuclear magnetic resonance.

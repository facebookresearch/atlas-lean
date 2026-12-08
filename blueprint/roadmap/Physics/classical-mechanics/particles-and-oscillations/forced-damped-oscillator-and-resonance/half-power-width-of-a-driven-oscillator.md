# Absorbed power and half-power width of a driven damped oscillator

For $m\ddot x + m\gamma\dot x + m\omega_0^2x = F_0\cos\omega t$ with $\gamma>0$, the steady-state mean absorbed power is $P(\omega) = \frac{F_0^2}{2m}\frac{\gamma\omega^2}{(\omega_0^2-\omega^2)^2+\gamma^2\omega^2}$; it is largest at $\omega = \omega_0$, and the two half-power frequencies differ by exactly $\gamma$.

Let $m,\omega_0,\gamma>0$, $F_0\ne0$ real and $\omega>0$. The steady-state solution is $x(t) = \mathrm{Re}(\hat x e^{i\omega t})$ with $\hat x = F_0/(m(\omega_0^2-\omega^2+i\gamma\omega))$. Its time-averaged input power $\langle F\dot x\rangle$ equals its mean dissipated power $m\gamma\langle\dot x^2\rangle$ and equals $P(\omega)$ above. Moreover:

1. $P$ has a unique maximum on $(0,\infty)$ at $\omega_0$, with $P(\omega_0) = F_0^2/(2m\gamma)$.
2. $P(\omega) = P(\omega_0)/2$ exactly at $\omega_\pm = \tfrac12\left(\sqrt{\gamma^2+4\omega_0^2}\pm\gamma\right)$, so $\omega_+-\omega_- = \gamma$ and $\omega_+\omega_- = \omega_0^2$.
3. With $Q = \omega_0/\gamma$, the relative full width at half power is $(\omega_+-\omega_-)/\omega_0 = 1/Q$.

See also: [Energy dissipation of the free damped oscillator](energy-dissipation.md).

See also: [Amplitude of the forced damped oscillator's steady state](damped-oscillator-amplitude.md).

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 23-2 and 23-4: [Chapter 23](https://www.feynmanlectures.caltech.edu/I_23.html).
- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. I, New Millennium Edition (Basic Books, 2010), online edition by the California Institute of Technology, Secs. 24-1 and 24-2: [Chapter 24](https://www.feynmanlectures.caltech.edu/I_24.html).

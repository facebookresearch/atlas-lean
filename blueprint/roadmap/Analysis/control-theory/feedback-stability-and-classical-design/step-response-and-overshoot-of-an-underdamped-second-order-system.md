# Step response and overshoot of an underdamped second-order system

Let $\omega > 0$ and $0 < \zeta < 1$, and put $r = \sqrt{1 - \zeta^2}$ and $\omega_d = \omega r$. The unit-step equation

$$\ddot x + 2\zeta\omega\, \dot x + \omega^2 x = \omega^2, \qquad x(0) = \dot x(0) = 0,$$

has a unique displacement and velocity on $[0, \infty)$, with derivatives taken within $[0, \infty)$, so right derivatives at $0$. For $t \ge 0$ the displacement is

$$x(t) = 1 - e^{-\zeta\omega t}\Big(\cos \omega_d t + \frac{\zeta}{r} \sin \omega_d t\Big) = 1 - \frac{e^{-\zeta\omega t}}{r}\, \sin(\omega_d t + \arccos \zeta),$$

and its velocity is $\dot x(t) = \dfrac{\omega}{r}\, e^{-\zeta\omega t} \sin \omega_d t$. The displacement tends to $1$ as $t \to \infty$. It attains its maximum on $[0, \infty)$ at its first positive stationary point $t^* = \pi/\omega_d$, and the overshoot is

$$x(t^*) - 1 = e^{-\pi\zeta/r} .$$

## Sources

- K. J. Åström and R. M. Murray, *Feedback Systems: An Introduction for Scientists and Engineers*, 2nd ed., Princeton University Press, 2021 (electronic edition v3.0i, <http://fbsbook.org>), Section 7.3: the second-order system (7.22)–(7.23) (p. 7-18), its step response (7.24) for $\zeta < 1$ and the form (7.25) with $\varphi = \arccos \zeta$ (pp. 7-19–7-20), and the maximum overshoot $M_p = e^{-\pi\zeta/\sqrt{1-\zeta^2}}$ (p. 7-20 and Table 7.1).

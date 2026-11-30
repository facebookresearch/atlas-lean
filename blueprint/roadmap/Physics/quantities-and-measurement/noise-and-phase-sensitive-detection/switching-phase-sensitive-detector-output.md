# Output of a switching phase-sensitive detector

Averaging a signal over whole reference periods with a square-wave reference turns a sinusoid $V_0\sin(\omega t + \phi)$ into the DC level $(2V_0/\pi)\cos\phi$, rejects constant offsets and even harmonics, and passes odd harmonics with weight $1/m$.

Let $\omega > 0$, $T_m = 2\pi/\omega$ and let $N \ge 1$ be an integer. The switching detector multiplies its input by the square wave $s(t)$ equal to $+1$ on $[kT_m, kT_m + T_m/2)$ and $-1$ on $[kT_m + T_m/2, (k + 1)T_m)$ for every integer $k$, and averages over $N$ whole periods:

$$
D[V] = \frac{1}{NT_m}\int_0^{NT_m} s(t)\, V(t)\, dt.
$$

**Theorem.** For real amplitudes and phases:

1. $D[V_0\sin(\omega t + \phi)] = \dfrac{2V_0}{\pi}\cos\phi$;
2. for every integer $m \ge 1$, $D[V_m\sin(m\omega t + \psi)] = \dfrac{(1 - (-1)^m)\,V_m\cos\psi}{m\pi}$, which is $\dfrac{2V_m\cos\psi}{m\pi}$ for odd $m$ and $0$ for even $m$;
3. $D[c] = 0$ for every constant $c$;
4. $D$ is linear, so for an input that is a finite sum of such terms the output is the sum of the outputs; a quadrature channel, with reference $s(t + T_m/4)$, gives $(2V_0/\pi)\sin\phi$ for the input of part 1. When $V_0>0$, the two channels together determine the amplitude $V_0$ uniquely and the phase $\phi$ modulo $2\pi$; when $V_0=0$, both outputs vanish for every $\phi$, so the phase is undetermined.

The odd-harmonic response of part 2 is the reason a sinusoidal reference is preferred when the input contains harmonics at $3\omega$, $5\omega$, and so on; with the reference $2\sin(\omega t)$ instead of $s$, orthogonality on whole periods gives $V_0\cos\phi$ and rejects every harmonic $m \ne 1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

By periodicity the average over $N$ periods equals the average over one. On one period, $\int_0^{T_m/2}\sin(m\omega t + \psi)\,dt = \frac{\cos\psi - \cos(m\pi + \psi)}{m\omega}$ and $\int_{T_m/2}^{T_m}\sin(m\omega t + \psi)\,dt = \frac{\cos(m\pi + \psi) - \cos\psi}{m\omega}$, with $\cos(m\pi + \psi) = (-1)^m\cos\psi$; their difference divided by $T_m$ gives part 2, and $m = 1$ gives part 1. A constant integrates to equal amounts on both half-periods. The quadrature channel is part 1 with $\phi$ replaced by $\phi - \pi/2$.

## Sources

- University of California, Berkeley, Physics 111B Advanced Experimentation Laboratory, *Appendix D: the Phase Sensitive (Lock-In) Detector* (Low Light Signal Measurements), [lab page](https://experimentationlab.berkeley.edu/appendices/LLS-Appendix-D-the-Phase-Sensitive-Lock-In-Detector/): the switching detector and its output $(2V_0/\pi)\cos\phi$.
- University of California, Berkeley, Physics 111B Experimentation Lab, [course site](http://experimentationlab.berkeley.edu/): course goals and manual appendices on noise and lock-in detection.

# Rosen-Zener Two-State Transition Formula

For a two-state system with constant detuning and a hyperbolic-secant coupling pulse, the exact transition probability is $\sin^2(A/2)\,\mathrm{sech}^2(\pi\Delta T/2)$, so transitions without a level crossing are exponentially suppressed in the detuning times the pulse duration.

Let $\hbar>0$, $\Delta\in\mathbb{R}$, $\Omega_0\in\mathbb{R}$ and $T>0$, and set $\Omega(t)=\Omega_0\,\mathrm{sech}(t/T)$. Consider the Hamiltonian

$$
H(t)=\frac{\hbar}{2}\begin{pmatrix}-\Delta & \Omega(t)\\ \Omega(t) & \Delta\end{pmatrix},\qquad t\in\mathbb{R},
$$

so the bare energies are separated by the constant gap $\hbar|\Delta|$ and the coupling is $(\hbar\Omega_0/2)\,\mathrm{sech}(t/T)$. Let $c(t)=(c_1(t),c_2(t))^{T}$ solve $i\hbar\,\dot c=H(t)c$ with $\lim_{t\to-\infty}|c_1(t)|=1$. Then $\lim_{t\to+\infty}|c_2(t)|$ exists and

$$
P:=\lim_{t\to+\infty}|c_2(t)|^2=\sin^2\!\left(\frac{A}{2}\right)\mathrm{sech}^2\!\left(\frac{\pi\Delta T}{2}\right),\qquad A=\int_{-\infty}^{\infty}\Omega(t)\,dt=\pi\Omega_0T .
$$

Consequently $P\le 4e^{-\pi|\Delta|T}$, and at resonance $\Delta=0$ the probability reduces to the pulse-area law $P=\sin^2(A/2)$.

## Context

The Rosen-Zener model is the prototype of nonadiabatic transitions between non-crossing states, as in collision-induced transitions across a constant energy gap and in pulsed laser excitation, and it contrasts with the Landau-Zener crossing case.

## Depends on

None.

## Proof depends on

None.

## Expansion

Passing to the interaction picture and changing variables to $z=(1+\tanh(t/T))/2\in(0,1)$ turns the second-order equation for the interaction-picture amplitude of state 2 into the Gauss hypergeometric equation with parameters $a=\Omega_0T/2$, $b=-\Omega_0T/2$ and $c=\tfrac12+i\Delta T/2$. The initial condition at $t=-\infty$, that is $z=0$, selects one Frobenius solution, and Gauss's summation formula for ${}_2F_1$ at $z=1$ gives the final amplitude as a ratio of Gamma functions. The reflection formula $\Gamma(w)\Gamma(1-w)=\pi/\sin(\pi w)$ and the identity $|\Gamma(\tfrac12+iy)|^2=\pi/\cosh(\pi y)$ reduce its modulus squared to the stated product. Prerequisites include the hypergeometric function, Gauss's summation theorem, Gamma-function identities, and existence of amplitude limits for ODEs with integrable coefficients.

## Sources

- [N. Rosen, C. Zener, Double Stern-Gerlach Experiment and Related Collision Phenomena, Phys. Rev. 40, 502-507 (1932)](https://doi.org/10.1103/PhysRev.40.502)

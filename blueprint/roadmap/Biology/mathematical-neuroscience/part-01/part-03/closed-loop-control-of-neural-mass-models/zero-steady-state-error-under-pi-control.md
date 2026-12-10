# Zero steady-state error under PI control

This page concerns the long-run tracking error of a proportional-integral (PI) controller acting on a Jansen–Rit-type neural mass model linearized at its fixed point. The desired output is held constant, and the gains make the closed loop stable.

**Neural mass model.** The Jansen–Rit-type model has a pyramidal population and excitatory and inhibitory feedback interneuron populations. Their synapses have average excitatory and inhibitory gains $H_e$ and $H_i$. Epileptic activity is modelled as the high-amplitude limit cycle born when the fixed point loses stability in a Hopf bifurcation as $H_e$ increases or $H_i$ decreases. Linearizing at the fixed point gives a rational transfer function $G(s)$, in the Laplace variable $s$, from stimulation input $u$ to the output $y$ (the pyramidal potential, read as the local field potential).

**PI control.** With error $e(t) = r(t) - y(t)$, where $r(t)$ is the desired output (reference), the stimulation is $u(t) = K_p e(t) + K_i \int_0^t e$, i.e. $C(s) = K_p + K_i/s$. Here $K_p$ is the proportional gain and $K_i$ is the integral gain. The closed loop has characteristic equation $\Delta(s) = s + (K_p s + K_i)\, G(s) = 0$. The stabilizing region is the set of $(K_p, K_i)$ for which every root of $\Delta$ has negative real part. A constant reference is $r(t) = a$ for all $t \ge 0$, with $a$ a real constant.

**Proposition.** If the gains $(K_p, K_i)$ lie in the stabilizing region, so that the closed loop is stable, the integral action drives the error to zero for any constant reference $r(t) = a$, that is, $\lim_{t\to\infty} e(t) = 0$ and $y(t) \to a$.

## Expansion

Zero steady-state error follows from the final value theorem. The error transfer function $1/(1 + C(s)G(s))$ vanishes at $s = 0$ because $C(s)$ has a pole there, so $\lim_{t\to\infty} e(t) = \lim_{s \to 0} s \cdot \frac{a}{s} \cdot \frac{1}{1 + C(s)G(s)} = 0$ when the closed loop is stable. The source ran noisy simulations with hyper-excitation ($H_e = 7$ mV, $K_p = 310$, $K_i = 2$) and with weak inhibition ($H_i = 17$ mV, $K_p = 90$, $K_i = 2$). In both, gains chosen inside the region suppressed the high-amplitude oscillation. A small residual error remained, because the noisy input never lets the loop reach a true steady state.

## Sources

- J. Wang, E. Niebur, J. Hu, X. Li, "Suppressing epileptic activity in a neural mass model using a closed-loop proportional-integral controller", Scientific Reports 6 (2016), 27344, Results, section "Theoretical results of the steady-state performance analysis", <https://doi.org/10.1038/srep27344> (PMC4895166).

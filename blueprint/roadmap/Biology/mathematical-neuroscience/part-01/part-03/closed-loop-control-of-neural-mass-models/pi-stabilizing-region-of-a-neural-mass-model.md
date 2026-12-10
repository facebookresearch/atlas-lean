# PI stabilizing region of a neural mass model

This page concerns proportional-integral (PI) control of a Jansen–Rit-type neural mass model linearized at its fixed point. It asks which pairs of proportional and integral gains $(K_p, K_i)$ make the closed loop stable, and it describes the boundary of that set by the stability boundary locus method.

**Neural mass model.** The Jansen–Rit-type model has a pyramidal population and excitatory and inhibitory feedback interneuron populations with connectivity constants $C_1, \dots, C_4$, the average numbers of synaptic contacts between the populations. Each population converts firing rate to mean membrane potential by a linear synaptic kernel

$$h_e(t) = \frac{H_e}{\tau_e}\, t\, e^{-t/\tau_e}, \qquad h_i(t) = \frac{H_i}{\tau_i}\, t\, e^{-t/\tau_i} \qquad (t \ge 0),$$

where $H_e$ and $H_i$ are the average excitatory and inhibitory synaptic gains and $\tau_e$ and $\tau_i$ are the excitatory and inhibitory synaptic time constants. The kernels have transfer functions $H_e\tau_e/(1 + \tau_e s)^2$ and $H_i\tau_i/(1 + \tau_i s)^2$ in the Laplace variable $s$. Each population converts potential to rate by the sigmoid $S(v) = 2e_0/(1 + e^{r(v_0 - v)})$, where $2e_0$ is the maximum firing rate, $v_0$ is the potential at which the rate is $e_0$, and $r$ is the steepness. Linearizing at the fixed point gives a rational transfer function $G(s) = Y(s)/U(s)$ from stimulation input $u$ to the output $y$ (the pyramidal potential, read as the local field potential). Here the source replaces $S$ by its linear approximation around $v = v_0$, and $Y$ and $U$ are the Laplace transforms of $y$ and $u$.

**PI control.** With error $e(t) = r(t) - y(t)$, where $r(t)$ is the desired output (a reference signal, not the sigmoid steepness $r$), the stimulation is $u(t) = K_p e(t) + K_i \int_0^t e$, i.e. $C(s) = K_p + K_i/s$. Here $K_p$ is the proportional gain and $K_i$ is the integral gain. The closed loop has characteristic equation

$$\Delta(s) = s + (K_p s + K_i)\, G(s) = 0 \quad (\text{after clearing denominators: a degree-7 polynomial}).$$

The stabilizing region is the set of $(K_p, K_i)$ for which every root of $\Delta$ has negative real part. Write $j$ for the imaginary unit and $G(j\omega) = R(\omega) + j I(\omega)$ with $R(\omega)$ and $I(\omega)$ real. $\mathrm{Re}$ and $\mathrm{Im}$ denote real and imaginary parts.

**Theorem (stability boundary locus).** Real-coefficient roots cross the imaginary axis either at $s = 0$ or as a pair $\pm j\omega$, $\omega > 0$, so the boundary of the stabilizing region in the $(K_p, K_i)$ plane consists of the line $K_i = 0$ (root at $s = 0$, whenever $G(0) \ne 0$ is finite) and the curve $K_p(\omega) = -R(\omega)/(R(\omega)^2 + I(\omega)^2)$, $K_i(\omega) = -\omega I(\omega)/(R(\omega)^2 + I(\omega)^2)$, $\omega > 0$. For the neural mass model the constant term of $\Delta$ is proportional to $K_i H_e \tau_e$, so by the sign condition of the Routh criterion stability requires $K_i > 0$. Following the curve in the direction of increasing $\omega$, the stabilizing side is the one on which the Jacobian of $(\mathrm{Re}\,\Delta(j\omega), \mathrm{Im}\,\Delta(j\omega))$ with respect to $(K_p, K_i)$ has negative determinant; for the neural mass model this is the right side. The exact stabilizing region is the set above $K_i = 0$ and to the right of the curve.

## Expansion

Substituting $s = j\omega$ into $j\omega + (K_i + j\omega K_p)(R + jI) = 0$ and separating real and imaginary parts gives $K_i R - \omega K_p I = 0$ and $K_i I + \omega K_p R = -\omega$. This is a linear system in $(K_p, K_i)$, and its solution is the stated curve. This is the D-partition (stability-boundary-locus) method, which turns the search for stabilizing gains into plotting one parametric curve.

## Sources

- J. Wang, E. Niebur, J. Hu, X. Li, "Suppressing epileptic activity in a neural mass model using a closed-loop proportional-integral controller", Scientific Reports 6 (2016), 27344, Results, Lemmas 1–2 and Theorem 1, <https://doi.org/10.1038/srep27344> (PMC4895166).

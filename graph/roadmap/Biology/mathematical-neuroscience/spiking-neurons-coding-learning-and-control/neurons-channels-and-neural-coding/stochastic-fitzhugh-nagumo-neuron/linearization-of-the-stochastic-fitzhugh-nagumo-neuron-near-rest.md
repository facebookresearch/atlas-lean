# Linearization of the stochastic FitzHugh–Nagumo neuron near rest

Let $f(v,w)=v-v^3/3-w+I$ and $g(v,w)=\varepsilon(v+\alpha-\beta w)$ with $\varepsilon>0$ and $\beta>0$, and consider the Stratonovich system

$$dv_t=f(v_t,w_t)\,dt,\qquad dw_t=g(v_t,w_t)\,dt+h(w_t)\circ dB_t,$$

with additive channel noise $h(w)=\sigma_0$ or multiplicative noise $h(w)=\sigma_0 w$. Write $X=(v,w)$, $F=(f,g)$, $H=(0,h)$. In the **excitable regime** the deterministic field has a unique equilibrium $X_e=(v_e,w_e)$ whose Jacobian has eigenvalues $-\mu\pm i\nu$ with $\mu>0$, so $X_e$ is a stable focus and the global attractor; noise can still trigger large excursions (spikes).

**Theorem.** (i) The system has a unique solution generating a random dynamical system, which has a global random pullback attractor. (ii) Write $X_t-X_e$'s drift as $DF(X_e)(X_t-X_e)+\bar F(X_t-X_e)$ with $\bar F=\bigl(-\tfrac13(v+2v_e)(v-v_e)^2,\,0\bigr)$, so that $\|\bar F(X-X_e)\|\le\gamma(r)\|X-X_e\|$ for $\|X-X_e\|\le r$, where $\gamma(r)=r^2/3+|v_e|r\to 0$. Let $\bar X$ solve the linearized system

$$d\bar X_t=DF(X_e)\bar X_t\,dt+H(\bar X_t+X_e)\circ dB_t,\qquad \bar X_0=X_0-X_e,$$

and let $\tau=\inf\{t>0:\|X_t-X_e\|\ge r\}$ with $\|X_0-X_e\|<r$. There is a constant $C$ independent of $r$ such that, for all $t\ge 0$,

$$\sup_{t\le\tau}\|X_t-X_e-\bar X_t\|\le C\gamma(r)\,r\quad\text{(additive noise)},\qquad \mathbb E\|X_{t\wedge\tau}-X_e-\bar X_{t\wedge\tau}\|^2\le C\gamma(r)^2r^2\quad\text{(multiplicative noise)}.$$

**Leaky integrate-and-fire embedding.** Take additive noise (for multiplicative noise, apply the construction to the additive approximation $d\tilde X_t=DF(X_e)\tilde X_t\,dt+H(X_e)\circ dB_t$, $\tilde X_0=X_0-X_e$, of Eq. (3.12), whose mean-square error up to the exit time of the ball of radius $r_0$ is at most $Cr_0^2$ by Eq. (3.13)). The linear change of coordinates $Y=Q^{-1}\bar X$ puts $DF(X_e)$ in real Jordan form. When $\mu\ll\nu$, averaging over the fast rotation approximates $\|Y_t\|$ by the radial process $R_t$ solving

$$dR_t=\Bigl[\frac{\sigma^2}{2R_t}-\mu R_t\Bigr]dt+\sigma\,d\tilde B_t$$

(Eq. (4.3)), where $\sigma>0$ is a constant determined by $Q$ and $\sigma_0$ and $\tilde B$ is a standard Brownian motion: a one-dimensional SDE of leaky integrate-and-fire type with leak rate $\mu$. Declaring a spike when $R_t$ first reaches a threshold $r_0>0$ and resetting gives interspike intervals $\tau_0=\inf\{t>0:R_t\ge r_0\}$. In its numerical comparison the source instead models firing by the hazard rate $\alpha(r)=(\nu/2\pi)/(1+e^{(a^*-r)/b^*})$, with $a^*,b^*$ fitted to simulations of the full model (Eqs. (4.6)-(4.8)).

## Expansion

For (ii), the difference $X_t-X_e-\bar X_t$ is driven only by the nonlinear remainder $\bar F$, which before the exit time $\tau$ is bounded by $\gamma(r)r$ because the stable linear part damps the accumulated error; the estimate is pathwise for additive noise and in mean square for multiplicative noise (proofs in the paper's appendix). In the rotated coordinates the linearized process is a damped stochastic oscillator; the Baxendale–Greenwood averaging theorem approximates it by an Ornstein–Uhlenbeck process up to the rotation $e^{-i\nu t}$, whose amplitude plays the role of the membrane potential of a leaky integrate-and-fire neuron. The sub-threshold small oscillations of the FitzHugh–Nagumo neuron are thereby the integrate phase, and the large excursions correspond to the fire-and-reset step.

## Depends on

- [The FitzHugh–Nagumo vector field](../../../fitzhugh-nagumo-model/field.md)
- [Rest states](../../../fitzhugh-nagumo-model/is-equilibrium.md)
- [The Jacobian](../../../fitzhugh-nagumo-model/jacobian.md) and [its action on displacements](../../../fitzhugh-nagumo-model/linearized-drift.md)
- [Recovery-channel noise](../../../fitzhugh-nagumo-model/coeff.md)
- [The drift remainder](../../../fitzhugh-nagumo-model/drift-remainder.md) and [its radius factor](../../../fitzhugh-nagumo-model/remainder-modulus.md)
- [The Stratonovich integral](../../../../../Probability/stochastic-calculus/stochastic-differential-equations/ito-stratonovich-capstone/stratonovich-integral-for-continuous-semimartingales.md)

## Proof depends on

- [The drift decomposition at equilibrium](../../../fitzhugh-nagumo-model/field-eq-linearized-drift-add-remainder.md)
- [The local Euclidean remainder bound](../../../fitzhugh-nagumo-model/norm-drift-remainder-le.md) and [vanishing of the radius factor](../../../fitzhugh-nagumo-model/tendsto-remainder-modulus.md)
- [The translated noise coefficient](../../../fitzhugh-nagumo-model/coeff-add-sub.md)
- Global well-posedness and the cocycle property for the Stratonovich system.
- A random absorbing set and the pullback attractor criterion.
- Exponential decay of the stable linear flow and the additive pathwise error bound up to exit.
- Stopped mean-square estimates for multiplicative noise and for the approximation with frozen noise.
- [Baxendale–Greenwood averaging for a noisy linear focus](../../single-neuron-dynamics-and-excitability/morris-lecar-subthreshold-dynamics/ornstein-uhlenbeck-modulated-rotation-near-the-stochastic-morris-lecar-rest-point.md)
- The radial equation for the planar Ornstein–Uhlenbeck process.

## Sources

- M. E. Yamakou, T. D. Tran, L. H. Duc, J. Jost, "The stochastic Fitzhugh–Nagumo neuron model in the excitable regime embeds a leaky integrate-and-fire model", Journal of Mathematical Biology 79(2) (2019) 509–532, <https://doi.org/10.1007/s00285-019-01366-z>, PMCID PMC6647150. Eqs. (2.1), (3.1) and (3.8)–(3.13), Theorems 3.1–3.2 and Section 4.

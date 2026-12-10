# Well-posedness and attractor of stochastic FHN

This page concerns the stochastic FitzHugh–Nagumo neuron with additive or multiplicative channel noise. It asks whether the stochastic system is well posed, and what replaces the deterministic resting state as its long-time asymptotic state once noise is present.

Let $f(v,w)=v-v^3/3-w+I$ and $g(v,w)=\varepsilon(v+\alpha-\beta w)$ with $\varepsilon>0$ and $\beta>0$. Here $v$ is the membrane potential, $w$ is the recovery variable, $I$ is a constant bias current, $\varepsilon$ is the time-scale separation parameter and $\alpha$ is a real parameter. Consider the Stratonovich system

$$
dv_t=f(v_t,w_t)\,dt,\qquad dw_t=g(v_t,w_t)\,dt+h(w_t)\circ dB_t,
$$

with additive channel noise $h(w)=\sigma_0$ or multiplicative noise $h(w)=\sigma_0 w$. Here $B$ is a standard Brownian motion, $\circ\, dB_t$ denotes the Stratonovich integral and $\sigma_0$ is the noise amplitude. Write $X=(v,w)$, $F=(f,g)$, $H=(0,h)$, so that the system reads $dX_t=F(X_t)\,dt+H(X_t)\circ dB_t$.

The Brownian motion is the canonical process on the space of continuous paths $\omega$ with $\omega(0)=0$, with Wiener measure and the Wiener shift $\theta_t\omega(\cdot)=\omega(t+\cdot)-\omega(t)$. A solution generates a random dynamical system when its solution map $\varphi(t,\omega)X_0=X_t(\omega)$ satisfies $\varphi(0,\omega)=\mathrm{id}$ and the cocycle property $\varphi(t+s,\omega)=\varphi(t,\theta_s\omega)\varphi(s,\omega)$. A global random pullback attractor is a compact random set $A(\omega)$, depending measurably on $\omega$, that is invariant, $\varphi(t,\omega)A(\omega)=A(\theta_t\omega)$, and attracts every compact random set $D$ in the pullback sense, $\lim_{t\to\infty}d\bigl(\varphi(t,\theta_{-t}\omega)D(\theta_{-t}\omega)\mid A(\omega)\bigr)=0$, where $d(\cdot\mid\cdot)$ is the Hausdorff semi-distance.

**Theorem.** The system has a unique solution generating a random dynamical system, which has a global random pullback attractor.

## Depends on

- [The FitzHugh–Nagumo vector field](../../../fitzhugh-nagumo-model/field.md)

## Proof depends on

None.

## Sources

- M. E. Yamakou, T. D. Tran, L. H. Duc, J. Jost, "The stochastic Fitzhugh–Nagumo neuron model in the excitable regime embeds a leaky integrate-and-fire model", Journal of Mathematical Biology 79(2) (2019) 509–532, <https://doi.org/10.1007/s00285-019-01366-z>, PMCID PMC6647150. Theorem 3.1.

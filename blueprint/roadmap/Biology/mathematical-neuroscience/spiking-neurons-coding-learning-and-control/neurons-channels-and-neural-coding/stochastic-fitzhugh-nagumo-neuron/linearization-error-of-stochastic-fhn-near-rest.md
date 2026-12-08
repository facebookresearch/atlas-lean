# Linearization error of stochastic FHN near rest

This page compares the stochastic FitzHugh–Nagumo neuron in the excitable regime with its linearization at the resting state. It asks how far the two processes can move apart before the solution first leaves a small ball around the equilibrium.

Let $f(v,w)=v-v^3/3-w+I$ and $g(v,w)=\varepsilon(v+\alpha-\beta w)$ with $\varepsilon>0$ and $\beta>0$. Here $v$ is the membrane potential, $w$ is the recovery variable, $I$ is a constant bias current, $\varepsilon$ is the time-scale separation parameter and $\alpha$ is a real parameter. Consider the Stratonovich system

$$
dv_t=f(v_t,w_t)\,dt,\qquad dw_t=g(v_t,w_t)\,dt+h(w_t)\circ dB_t,
$$

with additive channel noise $h(w)=\sigma_0$ or multiplicative noise $h(w)=\sigma_0 w$. Here $B$ is a standard Brownian motion, $\circ\, dB_t$ denotes the Stratonovich integral and $\sigma_0$ is the noise amplitude. Write $X=(v,w)$, $F=(f,g)$, $H=(0,h)$, so that the system reads $dX_t=F(X_t)\,dt+H(X_t)\circ dB_t$, and let $X_t$ be its solution with initial point $X_0$.

In the **excitable regime** the deterministic field has a unique equilibrium $X_e=(v_e,w_e)$ whose Jacobian $DF(X_e)$, the matrix of partial derivatives of $F$ at $X_e$, has eigenvalues $-\mu\pm i\nu$ with $\mu>0$, so $X_e$ is a stable focus and the global attractor; noise can still trigger large excursions (spikes).

Write $X_t-X_e$'s drift as $DF(X_e)(X_t-X_e)+\bar F(X_t-X_e)$ with $\bar F=\bigl(-\tfrac13(v+2v_e)(v-v_e)^2,\,0\bigr)$, so that $\|\bar F(X-X_e)\|\le\gamma(r)\|X-X_e\|$ for $\|X-X_e\|\le r$, where $\gamma(r)=r^2/3+|v_e|r\to 0$ as $r\to 0$ and $\|\cdot\|$ is the Euclidean norm. Let $\bar X$ solve the linearized system

$$
d\bar X_t=DF(X_e)\bar X_t\,dt+H(\bar X_t+X_e)\circ dB_t,\qquad \bar X_0=X_0-X_e,
$$

and, for a radius $r>0$, let $\tau=\inf\{t>0:\|X_t-X_e\|\ge r\}$ with $\|X_0-X_e\|<r$ be the exit time of $X$ from the ball of radius $r$ about $X_e$. Write $t\wedge\tau=\min(t,\tau)$ and $\mathbb E$ for the expectation.

**Theorem.** There is a constant $C$ independent of $r$ such that, for all $t\ge 0$,

$$
\sup_{t\le\tau}\|X_t-X_e-\bar X_t\|\le C\gamma(r)\,r\quad\text{(additive noise)},\qquad \mathbb E\|X_{t\wedge\tau}-X_e-\bar X_{t\wedge\tau}\|^2\le C\gamma(r)^2r^2\quad\text{(multiplicative noise)}.
$$

## Expansion

The difference $X_t-X_e-\bar X_t$ is driven only by the nonlinear remainder $\bar F$, which before the exit time $\tau$ is bounded by $\gamma(r)r$ because the stable linear part damps the accumulated error; the estimate is pathwise for additive noise and in mean square for multiplicative noise (proofs in the paper's appendix).

## Depends on

- [The FitzHugh–Nagumo vector field](../../../fitzhugh-nagumo-model/field.md)
- [Well-posedness and attractor of stochastic FHN](well-posedness-and-attractor-of-stochastic-fhn.md)

## Proof depends on

None.

## Sources

- M. E. Yamakou, T. D. Tran, L. H. Duc, J. Jost, "The stochastic Fitzhugh–Nagumo neuron model in the excitable regime embeds a leaky integrate-and-fire model", Journal of Mathematical Biology 79(2) (2019) 509–532, <https://doi.org/10.1007/s00285-019-01366-z>, PMCID PMC6647150. Theorem 3.2.

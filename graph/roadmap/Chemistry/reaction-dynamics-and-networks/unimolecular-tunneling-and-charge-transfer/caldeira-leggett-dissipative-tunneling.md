# Caldeira–Leggett Dissipative Tunneling Suppression

For a particle in a metastable cubic well coupled linearly to an ohmic bath, the zero-temperature tunneling exponent $B$ in $\Gamma=Ae^{-B/\hbar}$ increases strictly with the friction coefficient $\eta$, linearly at weak damping and proportionally to $\eta q_0^2$ at strong damping.

Let a particle of mass $M>0$ move in the cubic potential $V(q)=\tfrac{27}{4}V_0(q/q_0)^2(1-q/q_0)$ with barrier height $V_0>0$ and exit point $q_0>0$ (so $V(q_0)=V(0)=0$ and the small-oscillation frequency is $\omega_0=\sqrt{27V_0/(2Mq_0^2)}$), coupled linearly to a bath of harmonic oscillators with ohmic spectral density $J(\omega)=\eta\omega$ (with a high-frequency cutoff removed at the end), $\eta\ge 0$. Integrating out the bath at zero temperature gives the Euclidean action

$$
S_\eta[q]=\int_{\mathbb{R}}\Big[\frac M2\dot q^2+V(q)\Big]d\tau+\frac{\eta}{4\pi}\int_{\mathbb{R}}\int_{\mathbb{R}}\frac{(q(\tau)-q(\tau'))^2}{(\tau-\tau')^2}\,d\tau\,d\tau' .
$$

A bounce is a nonconstant stationary path of $S_\eta$ with $q(\tau)\to 0$ as $|\tau|\to\infty$, and $B(\eta)=S_\eta[q_\eta]$. Assume that for each $\eta\ge 0$ there is a bounce $q_\eta$, unique up to time translation, depending smoothly on $\eta$, and that the decay rate has the semiclassical form $\Gamma=A(\eta)e^{-B(\eta)/\hbar}(1+o(1))$ as $\hbar\to 0$.

**Statement.**

1. Undamped value: $B(0)=\frac{36}{5}\,\frac{V_0}{\omega_0}$.
2. Strict monotonicity: $B'(\eta)=\frac{1}{4\pi}\iint\frac{(q_\eta(\tau)-q_\eta(\tau'))^2}{(\tau-\tau')^2}\,d\tau\,d\tau'>0$, so $B$ is strictly increasing in $\eta$ and dissipation exponentially suppresses tunneling.
3. Weak damping: $B(\eta)=B(0)+K_1\,\eta q_0^2+O(\eta^2)$ as $\eta\to 0$, with a pure number $K_1>0$ independent of $M$, $V_0$ and $q_0$.
4. Strong damping: $B(\eta)/(\eta q_0^2)\to K_\infty$ as $\eta\to\infty$ with $M$, $V_0$, $q_0$ fixed, for a pure number $K_\infty>0$.

## Context

The Caldeira–Leggett model is the standard framework for quantum tunneling of a coordinate coupled to a dissipative environment, from Josephson junctions to proton transfer in solution. It shows that friction suppresses tunneling exponentially, with an exponent change of order $\eta q_0^2/\hbar$.

## Depends on

- [Richardson–Althorpe Ring-Polymer Instanton Rate Theorem](richardson-althorpe-instanton-rate.md)

## Proof depends on

None.

## Expansion

Item 1 integrates the undamped bounce, obtained from energy conservation $\tfrac12M\dot q^2=V(q)$, via $B(0)=2\int_0^{q_0}\sqrt{2MV(q)}\,dq$. Item 2 is the envelope theorem: since $q_\eta$ is stationary, $dB/d\eta$ equals the explicit $\eta$-derivative of the action at the bounce, which is the nonlocal double integral, positive for a nonconstant path. Item 3 follows from item 2 at $\eta=0$ after rescaling $\tau$ by $1/\omega_0$ and $q$ by $q_0$, under which the double integral is scale invariant. Item 4 rescales time by $\eta q_0^2/V_0$ so the kinetic term becomes negligible and the bounce of the purely nonlocal action dominates. Prerequisites are existence, uniqueness and smooth dependence of bounces for the nonlocal action, the envelope theorem in a Sobolev-type space of paths, and the derivation of the influence-functional action from the bath model.

## Sources

- [A. O. Caldeira and A. J. Leggett, Quantum tunnelling in a dissipative system, Ann. Phys. 149 (1983) 374–456](https://doi.org/10.1016/0003-4916%2883%2990202-6)

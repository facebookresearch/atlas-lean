# Touboul-Brette dynamics and bifurcations of the adaptive exponential integrate-and-fire model

For the adaptive exponential integrate-and-fire model, the adaptation map from one reset to the next is well defined and continuous; its fixed points are tonic spiking, its periodic orbits are repeating spike patterns, and its local bifurcations occur only where its derivative equals $\pm 1$.

Let $C\dot v = -g_L(v - E_L) + g_L \Delta_T e^{(v - V_T)/\Delta_T} - w + I$, $\tau_w \dot w = a(v - E_L) - w$ with $C, g_L, \Delta_T, \tau_w > 0$, with reset $(v, w) \mapsto (v_r, w + d)$, $d > 0$, when $v$ blows up to $+\infty$ in finite time. Let $D$ be the set of $w$ such that the trajectory from $(v_r, w)$ blows up in finite time, and for $w \in D$ let $\Phi(w) = d + \lim_{t \uparrow T(w)} w(t)$, where $T(w)$ is the blow-up time.

**Theorem (Touboul and Brette, 2008).** Under the hypotheses above, $w(t)$ has a finite limit at the blow-up time, $D$ is open and $\Phi : D \to \mathbb{R}$ is continuous, and the successive reset values of the adaptation variable satisfy

$$
w_{n+1} = \Phi(w_n), \qquad n \ge 0 .
$$

A fixed point $w^*$ of $\Phi$ is a tonic-spiking orbit, stable when $\Phi$ is differentiable there with $|\Phi'(w^*)| < 1$, and a periodic orbit of $\Phi$ of minimal period $p$ is a firing pattern repeating every $p$ spikes. Changes of stability of such orbits can occur only where the derivative of the corresponding iterate equals $\pm 1$; where it equals $-1$ and the standard transversality and nondegeneracy conditions hold, the pattern period-doubles. Touboul and Brette exhibit, for specific reset parameters, regions of tonic spiking, bursting and numerically observed chaotic adaptation sequences.

## Depends on

- [Touboul bifurcation classification of nonlinear adaptive integrate-and-fire neurons](touboul-nonlinear-adaptive-if-bifurcations.md)

## Proof depends on

- [Touboul bifurcation classification of nonlinear adaptive integrate-and-fire neurons](touboul-nonlinear-adaptive-if-bifurcations.md)
- [Picard–Lindelöf theorem with an explicit existence interval](../../../../Analysis/ordinary-differential-equations/picard-iteration/picard-lindelof-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Subthreshold AdEx flow, finite-time blow-up and the finite limit of the adaptation variable.
2. Domain and continuity of the adaptation map and the correspondence between its orbits and firing patterns.
3. Local bifurcations of fixed and periodic points of the map, and the reset-parameter examples of tonic, bursting and chaotic regimes.

## Sources

- [J. Touboul and R. Brette, *Dynamics and bifurcations of the adaptive exponential integrate-and-fire model*, Biol. Cybern. 99 (2008), 319-334](https://doi.org/10.1007/s00422-008-0267-4)

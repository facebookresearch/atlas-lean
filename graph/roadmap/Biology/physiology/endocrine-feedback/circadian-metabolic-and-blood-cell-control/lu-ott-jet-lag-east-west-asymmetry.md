# Lu-Ott east-west asymmetry of jet-lag recovery

For circadian phase oscillators forced by the light-dark cycle, the Ott-Antonsen reduction gives a planar order-parameter equation; with intrinsic period longer than 24 hours, the source computes slower recovery from an eastward phase advance than from a westward delay.

Let $N\to\infty$ oscillators obey $\dot\theta_j=\omega_j+\frac KN\sum_k\sin(\theta_k-\theta_j)+F\sin(\sigma t+p-\theta_j)$ with $K,F,\sigma>0$ and Lorentzian natural frequencies of centre $\omega_0$ and width $\Delta>0$, on the Ott-Antonsen manifold with order parameter $z$. Let $w=ze^{-i(\sigma t+p)}$, and assume the parameters give a unique globally attracting equilibrium $w^*$ of the $w$-equation. After a shift $p\mapsto p+\Delta p$, let $T_\delta(\Delta p)$ be the first time at which $|w(t)-w^*|\le\delta$, starting from $w^*e^{-i\Delta p}$.

**Theorem (Lu, Klein-Cardena, Lee, Antonsen, Girvan and Ott, 2016).** Under the hypotheses above $w$ obeys the autonomous equation

$$
\dot w=\bigl(i(\omega_0-\sigma)-\Delta\bigr)w+\frac K2\bigl(w-|w|^2w\bigr)+\frac F2\bigl(1-w^2\bigr),
$$

and $T_\delta(\Delta p)$ is finite for every $\Delta p$ and $\delta>0$, generally with $T_\delta(\Delta p)\ne T_\delta(-\Delta p)$. For the source's parameter regime with $\omega_0<\sigma$ it computes $T_\delta(\Delta p)>T_\delta(-\Delta p)$ for advances $\Delta p>0$ of the sizes studied, the asymmetry reversing for $\omega_0>\sigma$.

## Depends on

None.

## Proof depends on

- [Ott–Antonsen invariant manifold for globally coupled phase oscillators](../../../mathematical-neuroscience/coupled-oscillators/ott-antonsen-invariant-manifold-for-globally-coupled-phase-oscillators.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Forced Kuramoto model of suprachiasmatic oscillators with Lorentzian natural frequencies and its Ott-Antonsen reduction
2. Autonomous planar equation in the frame rotating with the forcing, the entrained equilibrium and the effect of a phase shift as a rotation of the state
3. Recovery time to a tolerance neighbourhood of the entrained state, and the source's computed east-west asymmetry in its parameter regime

## Sources

- [Z. Lu, K. Klein-Cardena, S. Lee, T. M. Antonsen, M. Girvan and E. Ott, *Resynchronization of circadian oscillators and the east-west asymmetry of jet-lag*, Chaos 26 (2016), 094811](https://doi.org/10.1063/1.4954275)

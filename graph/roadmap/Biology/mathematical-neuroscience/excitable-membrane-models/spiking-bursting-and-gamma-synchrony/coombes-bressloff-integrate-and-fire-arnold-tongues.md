# Coombes–Bressloff mode-locking and Arnold tongues theorem for spiking neurons

This node covers the mode-locking and Arnold-tongue theorem of S. Coombes and P. C. Bressloff (1999) (building on J. P. Keener, F. C. Hoppensteadt, and J. Rinzel, 1981) for periodically forced leaky integrate-and-fire (LIF) neurons. Consider a leaky integrate-and-fire neuron with membrane potential $\dot{v} = -v/\tau + I_0 + A \sin(\omega t)$ (resetting to $0$ upon hitting threshold $v = 1$). Integrating between successive firing times $T_n$ induces a one-dimensional firing-time circle map $\phi_{n+1} = F(\phi_n) \pmod{1}$ on $\mathbb{S}^1$ for the stimulus phase $\phi_n = \omega T_n / (2\pi)$. Coombes and Bressloff proved:

1. In the subcritical forcing regime where $F$ is a strictly increasing homeomorphism of $\mathbb{S}^1$, the rotation number $\rho(I_0, A)$ is well-defined and continuous, generating a complete devil's staircase of rational $p{:}q$ phase-locked firing states organized into wedge-shaped *Arnold tongues* in the $(I_0, A)$ parameter plane whose boundaries are given explicitly by grazing/tangent bifurcations.
2. When forcing amplitude $A$ exceeds the invertibility threshold (where $F$ ceases to be monotonic due to non-monotone threshold crossings), the map becomes a discontinuous/non-invertible circle map exhibiting overlapping Arnold tongues, bistable mode-locking, period-doubling, and chaotic spike trains.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Exact closed-form derivation of the implicit firing-time map $G(T_n, T_{n+1}) = 1$ for a sinusoidally forced LIF neuron and reduction to the phase circle map $F : \mathbb{S}^1 \to \mathbb{S}^1$.
2. Characterization of the invertibility boundary $A_c(I_0, \omega)$ below which $F$ is a circle homeomorphism with monotone rotation number $\rho$, yielding the devil's staircase and exact $p{:}q$ Arnold-tongue boundaries.
3. Analysis of the non-invertible supercritical regime ($A > A_c$) establishing grazing discontinuities, tongue overlap, and chaotic interspike-interval sequences.

## Sources

- S. Coombes and P. C. Bressloff, "Mode locking and Arnold tongues in integrate-and-fire neural oscillators", *Physical Review E* 60 (1999), 2086–2096.
- J. P. Keener, F. C. Hoppensteadt, and J. Rinzel, "Integrate-and-fire models of nerve membrane response to oscillatory input", *SIAM Journal on Applied Mathematics* 41 (1981), 503–517.

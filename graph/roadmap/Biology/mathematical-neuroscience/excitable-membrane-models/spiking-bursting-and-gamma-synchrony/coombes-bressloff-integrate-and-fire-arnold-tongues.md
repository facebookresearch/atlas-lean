# Keener–Hoppensteadt–Rinzel and Coombes–Bressloff integrate-and-fire Arnold tongues

This node covers mode locking and Arnold tongues in periodically forced leaky integrate-and-fire (LIF) neurons, from J. P. Keener, F. C. Hoppensteadt, and J. Rinzel (1981) and S. Coombes and P. C. Bressloff (1999). Consider a leaky integrate-and-fire neuron with membrane potential $\dot{v} = -v/\tau + I_0 + A \sin(\omega t)$ (resetting to $0$ upon hitting threshold $v = 1$). Integrating between successive firing times $T_n$ gives a firing-time map, which induces a map $\phi_{n+1} = F(\phi_n) \pmod{1}$ of the stimulus phase $\phi_n = \omega T_n / (2\pi)$ at firing.

1. Keener, Hoppensteadt, and Rinzel (1981) introduced this firing map and analysed it with Poincaré's rotation-number theory for circle maps. When $F$ is an orientation-preserving homeomorphism of $\mathbb{S}^1$ (for example when $I_0 - |A| > 1/\tau$), the rotation number $\rho(I_0, A)$ is well defined and depends continuously on the parameters; rational rotation numbers correspond to mode-locked (periodic) firing patterns, the parameter regions of each rational value form wedge-shaped *Arnold tongues* in the $(I_0, A)$ plane, and $\rho$ as a function of the drive is a devil's staircase. When the forcing is strong enough that $F$ is no longer invertible, the firing map becomes discontinuous or non-monotone, and these sources report overlapping tongues, coexisting mode-locked states, and firing without periodic pattern, in part from numerical computation.
2. Coombes and Bressloff (1999) constructed the mode-locked solutions exactly from the firing-time map, determined their linear stability, and obtained from that stability analysis the explicit boundaries of the Arnold tongues, checked against direct numerical simulation; they extended the analysis to periodic synaptic input and to two synaptically coupled LIF oscillators.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Exact closed-form derivation of the implicit firing-time map $G(T_n, T_{n+1}) = 1$ for a sinusoidally forced LIF neuron and reduction to the phase map $F : \mathbb{S}^1 \to \mathbb{S}^1$.
2. The invertible regime: conditions under which $F$ is a circle homeomorphism, its rotation number and devil's staircase (Keener, Hoppensteadt, and Rinzel, 1981; Poincaré, 1885), and the mode-locked solutions with their linear stability and explicit Arnold-tongue boundaries (Coombes and Bressloff, 1999).
3. The non-invertible regime ($F$ discontinuous or non-monotone) and the tongue overlap and irregular firing reported there (Keener, Hoppensteadt, and Rinzel, 1981), separating what is proved from what is observed numerically.

## Sources

- S. Coombes and P. C. Bressloff, "Mode locking and Arnold tongues in integrate-and-fire neural oscillators", *Physical Review E* 60 (1999), 2086–2096.
- J. P. Keener, F. C. Hoppensteadt, and J. Rinzel, "Integrate-and-fire models of nerve membrane response to oscillatory input", *SIAM Journal on Applied Mathematics* 41 (1981), 503–517.
- H. Poincaré, "Sur les courbes définies par les équations différentielles (III)", *Journal de Mathématiques Pures et Appliquées* (4) 1 (1885), 167–244.

# Linear stability criterion for in-phase and anti-phase locking of two neural oscillators

For two identically and reciprocally weakly coupled neural oscillators, in-phase synchrony and anti-phase locking are always equilibria of the phase-difference equation, with linear stability determined solely by the sign of the derivative of the interaction function.

**Theorem.** Let $H \in C^1(\mathbb{R}/T\mathbb{Z}, \mathbb{R})$ be the averaged synaptic phase-interaction function of two identically and reciprocally weakly coupled neural oscillators ($\varepsilon > 0$), with phase difference $\phi = \theta_2 - \theta_1$ obeying $\dot{\phi} = \varepsilon\bigl(H(-\phi) - H(\phi)\bigr)$.

1. Both in-phase synchrony ($\phi^* = 0$) and anti-phase locking ($\phi^* = T/2$) are always phase-locked equilibria: $H_{\mathrm{odd}}(0) = H_{\mathrm{odd}}(T/2) = 0$.
2. Any phase-locked equilibrium $\phi^*$ ($H(-\phi^*) = H(\phi^*)$) has linearized eigenvalue

    $$
    \lambda(\phi^*) = -\varepsilon\bigl(H'(\phi^*) + H'(-\phi^*)\bigr) = -2\varepsilon\, H_{\mathrm{odd}}'(\phi^*).
    $$

    In particular, in-phase synchrony $\phi^* = 0$ is linearly asymptotically stable if $H'(0) > 0$ (and unstable if $H'(0) < 0$), and anti-phase locking $\phi^* = T/2$ is linearly asymptotically stable if $H'(T/2) > 0$ (and unstable if $H'(T/2) < 0$).

**Derivation.** Because $H$ is $T$-periodic, $-T/2 \equiv T/2 \pmod T$, so $H(-\phi) - H(\phi)$ vanishes at both $\phi = 0$ and $\phi = T/2$. Differentiating $\varepsilon(H(-\phi) - H(\phi))$ yields $-\varepsilon(H'(-\phi) + H'(\phi))$, which evaluates to $-2\varepsilon H'(0)$ at $\phi = 0$ and $-2\varepsilon H'(T/2)$ at $\phi = T/2$. For Type I oscillators ($Z(\phi) \propto 1 - \cos(2\pi\phi/T)$) with finite-duration alpha-function synapses slower than the action potential (Van Vreeswijk, Abbott, and Ermentrout 1994), excitatory coupling yields $H'(0) < 0$ (desynchronizing) while inhibitory coupling yields $H'(0) > 0$ (synchronizing).

## Depends on

- [Averaged synaptic phase-interaction function ($H$-function) of coupled neural oscillators](synaptic-phase-interaction-function.md)

## Proof depends on

- [Averaged synaptic phase-interaction function ($H$-function) of coupled neural oscillators](synaptic-phase-interaction-function.md)

## Sources

- D. Hansel, G. Mato, and C. Meunier, "Synchrony in excitatory neural networks," *Neural Computation* 7(2) (1995), 307–337. <https://doi.org/10.1162/neco.1995.7.2.307>
- C. Van Vreeswijk, L. F. Abbott, and G. B. Ermentrout, "When inhibition not excitation synchronizes neural firing," *Journal of Computational Neuroscience* 1(4) (1994), 313–321. <https://doi.org/10.1007/BF00961879>
- G. B. Ermentrout and D. H. Terman, *Mathematical Foundations of Neuroscience*, Springer, 2010, Ch. 8. <https://doi.org/10.1007/978-0-387-87708-2>

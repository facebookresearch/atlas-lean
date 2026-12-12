# Reentrant ring wavelength criterion

A unidirectional excitable pulse circulates steadily around a one-dimensional cardiac ring with positive diastolic interval only if the ring perimeter strictly exceeds the minimum dynamic wavelength given by the product of conduction velocity and refractory duration.

**Theorem.** Model a one-dimensional anatomical reentry loop of perimeter $L > 0$ carrying a single unidirectional periodic excitation pulse with action-potential-duration restitution $\mathrm{APD} : (0, \infty) \to (0, \infty)$ and conduction-velocity dispersion $c : (0, \infty) \to (0, \infty)$, both continuous and strictly increasing functions of the diastolic interval $D > 0$. A steady periodic reentrant pulse with diastolic interval $D > 0$ and rotation period $T = \mathrm{APD}(D) + D$ satisfies the **kinematic ring closure equation**

$$L = c(D)\,\bigl(\mathrm{APD}(D) + D\bigr).$$

Define the dynamic cardiac wavelength $\lambda(D) = c(D)\,\mathrm{APD}(D)$ and the minimal ring length

$$L_{\min} = \inf_{D > 0} c(D)\bigl(\mathrm{APD}(D) + D\bigr) = \lim_{D \to 0^+} c(D)\,\mathrm{APD}(D).$$

**1. (Minimum perimeter for steady reentry.)** No steady periodic reentrant wave with positive diastolic interval $D > 0$ exists when $L \le L_{\min}$.

**2. (Unique steady reentrant period above threshold.)** For every $L > L_{\min}$ with $L < \lim_{D \to \infty} c(D)(\mathrm{APD}(D) + D)$, there exists a unique diastolic interval $D^* > 0$ (and period $T^* = \mathrm{APD}(D^*) + D^*$) solving the closure equation, with positive excitable gap $G^* = c(D^*) D^* = L - \lambda(D^*) > 0$.

**Proof sketch.** Because $c(D) > 0$ and $\mathrm{APD}(D) + D > 0$ are continuous and strictly increasing on $(0, \infty)$, their product $\Phi(D) = c(D)(\mathrm{APD}(D) + D)$ is continuous and strictly increasing on $(0, \infty)$. Both right-hand limits $\lim_{D \to 0^+} c(D) \ge 0$ and $\lim_{D \to 0^+} \mathrm{APD}(D) \ge 0$ exist and are finite, so $\inf_{D > 0} \Phi(D) = \lim_{D \to 0^+} \Phi(D) = L_{\min}$, and $\Phi(D) > L_{\min}$ for every $D > 0$. Hence $\Phi(D) = L$ has no solution for $L \le L_{\min}$, and by the intermediate value theorem and strict monotonicity has a unique solution $D^* > 0$ for every $L$ in the open range of $\Phi$, with $G^* = \Phi(D^*) - \lambda(D^*) = c(D^*) D^* > 0$.

## Depends on

- [Action-potential-duration restitution stability criterion](action-potential-duration-restitution-stability.md)

## Proof depends on

None.

## Sources

- M. Courtemanche, L. Glass, and J. P. Keener, "Instabilities of a propagating pulse in a ring of excitable media", *Physical Review Letters* 70(14) (1993), 2182–2185, <https://doi.org/10.1103/PhysRevLett.70.2182>.
- J. Keener and J. Sneyd, *Mathematical Physiology II: Systems Physiology*, 2nd ed., Springer (2009), Chapter 12 (reentry on a one-dimensional ring and cardiac wavelength), <https://doi.org/10.1007/978-0-387-79388-7>.

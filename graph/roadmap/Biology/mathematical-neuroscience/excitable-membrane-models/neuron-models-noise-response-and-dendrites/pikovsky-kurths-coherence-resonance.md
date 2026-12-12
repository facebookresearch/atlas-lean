# Pikovsky-Kurths coherence resonance in noise-driven excitable systems

In a noise-driven excitable FitzHugh-Nagumo system, the regularity of noise-induced spiking is best at an intermediate noise level: the coefficient of variation of interspike intervals has a minimum, the phenomenon of coherence resonance.

Let $\varepsilon \dot x = x - x^3/3 - y$, $\dot y = x + a + D\xi(t)$ with $|a| > 1$ (excitable regime, stable rest state), $0 < \varepsilon \ll 1$, white noise $\xi$ and noise intensity $D > 0$, and let $R(D) = \sqrt{\operatorname{Var} T}/\langle T\rangle$ be the normalized fluctuation of the interspike interval $T$.

**Theorem (Pikovsky and Kurths, 1997).** Under the hypotheses above, writing $T = t_a + t_e$ as the activation (escape) time plus the excursion time, $\langle t_a \rangle$ decreases from infinity to zero as $D$ increases while $t_e$ is bounded below by the deterministic excursion time and its variance grows with $D$; consequently $R$ is non-monotone with

$$
R(D) \to 1 \ (D \to 0), \qquad \min_{D > 0} R(D) = R(D^*) < 1 \ \text{for some } 0 < D^* < \infty ,
$$

the minimum occurring where the activation time becomes comparable to the excursion time.

## Depends on

None.

## Proof depends on

- [Eyring–Kramers formula for reversible diffusions](../../../../Probability/large-deviations/eyring-kramers-formula/eyring-kramers-formula-rigorous-sharp-asymptotics-bovier-eckhoff-gayra.md)
- [Interspike interval statistics of the stochastic FitzHugh–Nagumo model](../../fitzhugh-nagumo-model/interspike-intervals-in-the-stochastic-fitzhugh-nagumo-model/interspike-interval-statistics-of-the-stochastic-fitzhugh-nagumo-model.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Decomposition of the interspike interval into activation and excursion phases.
2. Noise dependence of the mean and variance of each phase via escape-rate theory.
3. Existence of a minimum of the ISI coefficient of variation at intermediate noise.

## Sources

- [A. S. Pikovsky and J. Kurths, *Coherence resonance in a noise-driven excitable system*, Phys. Rev. Lett. 78 (1997), 775-778](https://doi.org/10.1103/PhysRevLett.78.775)

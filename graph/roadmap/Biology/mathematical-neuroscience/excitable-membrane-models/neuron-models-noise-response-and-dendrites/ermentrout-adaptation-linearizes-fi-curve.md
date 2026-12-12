# Ermentrout linearization of frequency-current curves by spike adaptation

Near a saddle-node on invariant circle bifurcation a neuron fires at a rate growing like $\sqrt{I - I_c}$; in the averaged model with slow spike-triggered adaptation the frequency-current curve becomes linear just above onset.

Let $\dot\theta = q(1 - \cos\theta) + (1 + \cos\theta)(I - I_c - g z)$ on the circle with $q > 0$, $g > 0$, and adaptation $\tau \dot z = -z + \tau \sum_k \delta(t - t_k)$ incremented at the spike times $t_k$ (passages of $\theta$ through $\pi$). The averaged model replaces $z$ by its cycle average $\tau f$, where $f$ is the firing frequency; let $G = g\tau$ and $C = \sqrt{q}/\pi$.

**Theorem (Ermentrout, 1998).** In the averaged model the frequency solves $f = C\sqrt{I - I_c - G f}$, so for $\Delta = I - I_c > 0$

$$
f = \frac{C^2 G}{2}\Big(\sqrt{1 + \frac{4\Delta}{C^2 G^2}} - 1\Big) = \frac{\Delta}{G} - \frac{\Delta^2}{C^2 G^3} + O(\Delta^3) ,
$$

a frequency-current curve that is linear at onset. For the spike-reset system the averaging is justified when $\tau$ is large compared with the interspike interval; since $1/f \to \infty$ as $\Delta \downarrow 0$ at fixed $\tau$, the linear law describes the full system only in the ordered limit $\tau \to \infty$ with $G$ fixed, for $\Delta$ in compact subsets of $(0, \infty)$.

## Depends on

None.

## Proof depends on

- [The theta model of type I excitability](../ermentrout-kopell-canonical-theta-model-for-type-i-excitability.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Theta-model normal form with a slow spike-triggered adaptation current and the averaged adaptation variable.
2. Self-consistency equation f = C sqrt(Delta - G f), its explicit positive root and expansion.
3. Justification of averaging in the ordered limit tau -> infinity with g tau fixed.

## Sources

- [B. Ermentrout, *Linearization of F-I curves by adaptation*, Neural Comput. 10 (1998), 1721-1729](https://doi.org/10.1162/089976698300017106)

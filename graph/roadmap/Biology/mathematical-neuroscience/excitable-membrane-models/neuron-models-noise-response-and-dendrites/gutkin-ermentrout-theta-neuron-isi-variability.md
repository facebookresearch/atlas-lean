# Gutkin-Ermentrout interspike interval variability of the noisy theta neuron

A theta neuron near the saddle-node on invariant circle bifurcation fires irregularly under noise: below threshold the interspike intervals are nearly exponential with coefficient of variation close to one, while above threshold the variability vanishes with the noise.

Let $d\theta = [1 - \cos\theta + (1 + \cos\theta)\beta]\, dt + \sigma(1 + \cos\theta) \circ dW_t$ on the circle with $\beta \in \mathbb{R}$ and $\sigma > 0$ small, where a spike is a passage of $\theta$ through $\pi$, and let $T$ be the interspike interval with coefficient of variation $C_V$.

**Theorem (Gutkin and Ermentrout, 1998).** Under the hypotheses above, for $\beta < 0$ (excitable regime) the interspike intervals are dominated by escape over the saddle, their distribution has an exponential tail with rate given by the escape rate $r(\beta, \sigma)$, and $C_V \to 1$ as $\sigma \to 0$; for $\beta > 0$ (oscillatory regime) $C_V \to 0$ as $\sigma \to 0$, with

$$
C_V = \sigma \sqrt{\frac{3}{8\pi}}\, \beta^{-3/4} + o(\sigma) \qquad (\beta > 0, \ \sigma \to 0) ,
$$

obtained from the small-noise variance $\operatorname{Var} T \approx \sigma^2 \int_{\mathbb{R}} (v^2 + \beta)^{-3}\, dv$ of the equivalent quadratic integrate-and-fire passage time; class I excitability thus produces Poisson-like irregular firing below threshold and regular firing above it.

## Depends on

- [Lindner-Longtin-Bulsara firing rate and CV of a white-noise-driven theta neuron](lindner-longtin-bulsara-noisy-theta-neuron-rate.md)

## Proof depends on

- [The theta model of type I excitability](../ermentrout-kopell-canonical-theta-model-for-type-i-excitability.md)
- [Eyring–Kramers formula for reversible diffusions](../../../../Probability/large-deviations/eyring-kramers-formula/eyring-kramers-formula-rigorous-sharp-asymptotics-bovier-eckhoff-gayra.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stochastic theta neuron and its Fokker-Planck equation on the circle.
2. Escape-rate asymptotics in the excitable regime and the exponential ISI tail.
3. Coefficient of variation in the excitable and oscillatory regimes.

## Sources

- [B. S. Gutkin and G. B. Ermentrout, *Dynamics of membrane excitability determine interspike interval variability: a link between spike generation mechanisms and cortical spike train statistics*, Neural Comput. 10 (1998), 1047-1065](https://doi.org/10.1162/089976698300017331)

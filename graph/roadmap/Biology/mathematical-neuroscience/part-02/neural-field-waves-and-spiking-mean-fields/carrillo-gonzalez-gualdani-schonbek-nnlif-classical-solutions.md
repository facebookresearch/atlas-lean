# Carrillo-Gonzalez-Gualdani-Schonbek classical solutions of the noisy integrate-and-fire Fokker-Planck equation

The nonlinear Fokker-Planck equation of noisy integrate-and-fire networks has unique local classical solutions, and a classical solution extends for as long as the network firing rate stays finite, so blow-up can occur only through divergence of the rate.

Let $\partial_t p + \partial_v\big[(-v + b N(t)) p\big] - a \partial_v^2 p = \delta(v - V_R) N(t)$ for $v < V_F$, $t > 0$, with $p(V_F, t) = 0$, $N(t) = -a\, \partial_v p(V_F, t)$, constants $a > 0$, $b \in \mathbb{R}$, reset $V_R < V_F$, and a smooth nonnegative initial density $p_0$ of unit mass with $p_0(V_F) = 0$ and compatible decay as $v \to -\infty$.

**Theorem (Carrillo, Gonzalez, Gualdani and Schonbek, 2013).** Under the hypotheses above, there is $T > 0$ and a unique classical solution on $[0, T)$, obtained by transforming the problem into a Stefan-like free-boundary problem; and if $T^\ast$ is the maximal existence time then

$$
T^\ast < \infty \implies \limsup_{t \uparrow T^\ast} N(t) = +\infty ,
$$

so the solution is global whenever the firing rate remains bounded; the mass $\int p(v,t)\, dv = 1$ is conserved.

## Depends on

None.

## Proof depends on

- [Fokker–Planck equation for a population of leaky integrate-and-fire neurons](../../fokker-planck-population-density-of-integrate-and-fire-neurons/fokker-planck-equation-for-a-population-of-leaky-integrate-and-fire-neurons.md)
- [Finite-time blow-up of excitatory noisy integrate-and-fire networks](../../neural-fields-rate-networks-and-oscillators/mean-field-limits-and-neural-fields/nonlinear-noisy-integrate-and-fire-population-model/not-exists-global-weak-solution.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Change of variables to a Stefan-like free-boundary problem.
2. Local existence and uniqueness of classical solutions by a fixed-point argument.
3. Continuation criterion: global existence while the firing rate is bounded.

## Sources

- [J. A. Carrillo, M. d. M. Gonzalez, M. P. Gualdani and M. E. Schonbek, *Classical solutions for a nonlinear Fokker-Planck equation arising in computational neuroscience*, Comm. Partial Differential Equations 38 (2013), 385-409](https://doi.org/10.1080/03605302.2012.747536)

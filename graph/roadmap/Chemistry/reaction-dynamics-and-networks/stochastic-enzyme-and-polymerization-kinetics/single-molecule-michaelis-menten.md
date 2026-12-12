# Single-Molecule Michaelis–Menten Equation

For a single enzyme turning over under the Michaelis–Menten scheme, the reciprocal mean waiting time between turnovers is a hyperbolic function of substrate concentration, and this law survives quasi-static conformational disorder with effective constants, even though the waiting-time distribution then becomes multi-exponential.

Basic scheme. A single enzyme molecule cycles through $E + S \rightleftharpoons ES \to E + P$, with substrate concentration $[S] > 0$ held constant, binding rate $k_1[S]$ with $k_1 > 0$, unbinding rate $k_{-1} \ge 0$, and catalytic rate $k_2 > 0$; the enzyme is regenerated instantly, so successive turnover times are i.i.d. and each is the absorption time of the two-state chain started in $E$. Put $\sigma = k_1[S] + k_{-1} + k_2$, $A = \sqrt{\sigma^2/4 - k_1 k_2 [S]}$, and $K_M = (k_{-1} + k_2)/k_1$.

Theorem (no disorder). The waiting time $\tau$ has Laplace transform $\mathbb{E}\, e^{-s\tau} = k_1 k_2 [S]/(s^2 + \sigma s + k_1 k_2 [S])$ and, when $A > 0$, density

$$
f(t) = \frac{k_1 k_2 [S]}{2A}\Bigl(e^{-(\sigma/2 - A)t} - e^{-(\sigma/2 + A)t}\Bigr), \qquad t \ge 0,
$$

with the limiting form $f(t) = k_1 k_2 [S]\, t\, e^{-\sigma t/2}$ when $A = 0$. Its mean and randomness parameter are

$$
\frac{1}{\langle \tau \rangle} = \frac{k_2 [S]}{[S] + K_M}, \qquad \frac{\langle (\tau - \langle\tau\rangle)^2 \rangle}{\langle\tau\rangle^2} = 1 - \frac{2 k_1 k_2 [S]}{\sigma^2} \in \Bigl[\tfrac12, 1\Bigr).
$$

Theorem (quasi-static disorder). Suppose the enzyme has finitely many conformers $i = 1, \dots, m$ with rate constants $k_1^{(i)} > 0$, $k_{-1}^{(i)} \ge 0$, $k_2^{(i)} > 0$ and Michaelis constants $K_M^{(i)}$, that the conformer is constant during each turnover, and that the conformer of a turnover is drawn with probabilities $w_i > 0$, $\sum_i w_i = 1$, not depending on $[S]$. Then the waiting-time density is the mixture $\sum_i w_i f_i(t)$ and

$$
\frac{1}{\langle \tau \rangle} = \frac{k_{2,\mathrm{eff}}\, [S]}{[S] + K_{M,\mathrm{eff}}}, \qquad \frac{1}{k_{2,\mathrm{eff}}} = \sum_{i=1}^{m} \frac{w_i}{k_2^{(i)}}, \qquad K_{M,\mathrm{eff}} = k_{2,\mathrm{eff}} \sum_{i=1}^{m} \frac{w_i K_M^{(i)}}{k_2^{(i)}} .
$$

As $[S] \to \infty$ the randomness parameter tends to $2\sum_i w_i (k_2^{(i)})^{-2} / (\sum_i w_i (k_2^{(i)})^{-1})^2 - 1$, which is at least $1$, with equality if and only if all $k_2^{(i)}$ coincide; a randomness parameter above $1$ therefore signals disorder in the catalytic step.

## Context

The single-molecule Michaelis–Menten equation reconciles stochastic turnover data from individual enzymes with classical ensemble kinetics while showing that the waiting-time distribution carries additional information on conformational dynamics.

## Depends on

None.

## Proof depends on

None.

## Expansion

The waiting time is the absorption time of a continuous-time Markov chain on $\{E, ES\}$ with absorption from $ES$ at rate $k_2$; solving the two backward equations in Laplace space gives the stated transform, and partial fractions give the density. The mean and variance come from the first two derivatives of the transform at $s = 0$, yielding $\langle\tau\rangle = \sigma/(k_1 k_2[S])$ and the randomness formula, whose bounds follow from $\sigma^2 \ge (k_1[S] + k_2)^2 \ge 4k_1k_2[S]$. For quasi-static disorder, linearity of expectation gives $\langle\tau\rangle = \sum_i w_i(1/k_2^{(i)} + K_M^{(i)}/(k_2^{(i)}[S]))$, an affine function of $1/[S]$, which rearranges to the hyperbola; the high-substrate randomness limit uses $f_i(t) \to k_2^{(i)} e^{-k_2^{(i)} t}$ and the Cauchy–Schwarz inequality. Prerequisites are absorption times of finite Markov chains, Laplace transforms of phase-type distributions, and mixtures of distributions; the physical justification that slow conformational interconversion yields $[S]$-independent turnover weights is a modelling hypothesis made explicit above.

## Sources

- S. C. Kou, B. J. Cherayil, W. Min, B. P. English and X. S. Xie, Single-molecule Michaelis–Menten equations, J. Phys. Chem. B 109 (2005) 19068–19081. [doi:10.1021/jp051490q](https://doi.org/10.1021/jp051490q)

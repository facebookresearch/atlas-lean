# Karlin–Levikson diffusion limits for temporally fluctuating selection

In a small population whose selection coefficient fluctuates from generation to generation, the allele frequency converges to a diffusion in which the fluctuations add both a variance term and a drift term; Karlin and Levikson derived these limits and the resulting fixation probabilities.

Let a haploid Wright–Fisher population of size $N$ have relative fitness $1 + s_t$ for the focal allele in generation $t$, where $s_1, s_2, \dots$ are independent with $\mathbb{E}[s_t] = \mu/N$, $\operatorname{Var}(s_t) = \sigma^2/N$ and $\mathbb{E}|s_t|^3 = o(1/N)$, and rescale time by $N$ generations.

**Theorem (Karlin and Levikson, 1974).** Under the hypotheses above, since the post-selection frequency is $x(1+s)/(1 + xs)$, the allele frequency converges to the diffusion on $[0,1]$ with drift and variance

$$
b(x) = x(1-x)\big(\mu - \sigma^2 x\big), \qquad a(x) = x(1-x) + \sigma^2x^2(1-x)^2,
$$

and the fixation probability from $p$ is the scale-function ratio $u(p) = \int_0^p\psi / \int_0^1\psi$ with $\psi(y) = \exp(-\int_0^y 2b/a)$. If instead the mean selection is specified on the log-fitness scale (fitness $e^{s_t}$ with $\mathbb{E}[s_t] = \mu/N$), the drift becomes $x(1-x)\big(\mu + \sigma^2(\tfrac12 - x)\big)$; the two parameterizations differ by the shift $\mu \mapsto \mu + \sigma^2/2$.

## Depends on

- [Dirichlet ratio $S(p)/S(1)$ of the scale function](../../diffusion-theory/selection-duality-and-general-one-dimensional-di/fixation-prob.md)

## Proof depends on

- [Dirichlet ratio $S(p)/S(1)$ of the scale function](../../diffusion-theory/selection-duality-and-general-one-dimensional-di/fixation-prob.md)
- [Diffusion approximation: tightness and a well-posed limit martingale problem give process-level convergence](../../../../Probability/markov-chains/martingale-problems/diffusion-approximation-framework-process-level.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Wright–Fisher model with random selection coefficients and its first two conditional moments.
2. Diffusion limit and its drift and variance in each parameterization.
3. Fixation probabilities from the scale function.

## Sources

- [S. Karlin and B. Levikson, *Temporal fluctuations in selection intensities: case of small population size*, Theor. Popul. Biol. 6 (1974), 383–412](https://doi.org/10.1016/0040-5809%2874%2990017-3)

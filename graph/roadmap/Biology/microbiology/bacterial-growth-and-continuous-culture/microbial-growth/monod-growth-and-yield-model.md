# Monod growth kinetics and batch-culture yield model

Monod's empirical rate law relates a microbial population's specific growth rate hyperbolically to a single limiting nutrient concentration $S \ge 0$ via maximal growth rate $\mu_{\max} > 0$ and half-saturation constant $K_S > 0$, coupling biomass growth to substrate depletion through a constant yield $Y > 0$.

**Definition.** Fix positive parameters: maximal specific growth rate $\mu_{\max} > 0$, half-saturation constant $K_S > 0$, and biomass-to-substrate yield coefficient $Y > 0$.

1. **Monod specific growth rate:** For limiting substrate concentration $S \ge 0$,

$$\mu(S) = \frac{\mu_{\max}\, S}{K_S + S}.$$

Since $K_S > 0$ and $S \ge 0$, the denominator never vanishes, $\mu(0) = 0$, $\mu(K_S) = \mu_{\max} / 2$, and $0 \le \mu(S) < \mu_{\max}$.

2. **Closed batch-culture ODE system:** For biomass concentration $X(t) \ge 0$ and substrate concentration $S(t) \ge 0$ in a well-mixed batch culture with initial conditions $X(0) = X_0 > 0$ and $S(0) = S_0 > 0$,

$$\frac{dX}{dt} = \mu(S)\, X = \frac{\mu_{\max}\, S}{K_S + S}\, X, \qquad \frac{dS}{dt} = -\frac{1}{Y}\, \mu(S)\, X \qquad (t \ge 0).$$

In algebraic form $\mu(S)$ coincides with the Michaelis–Menten saturation function, although $K_S$ is an empirical whole-cell growth parameter rather than an isolated enzyme binding constant.

## Depends on

- [Specific growth rate of exponential growth is ln 2 over the generation time](specific-growth-rate-and-generation-time.md)
- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md)

## Proof depends on

None.

## Sources

- J. Monod, "The Growth of Bacterial Cultures", *Annual Review of Microbiology* 3 (1949), 371–394, Sec. "Concentration of the Limiting Nutrient", Eq. (2). <https://doi.org/10.1146/annurev.mi.03.100149.002103>
- H. L. Smith and P. Waltman, *The Theory of the Chemostat: Dynamics of Microbial Competition*, Cambridge University Press (1995), Ch. 1, §1.1. <https://doi.org/10.1017/cbo9780511530043>

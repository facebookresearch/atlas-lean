# Break and sustain points of the core–periphery model

In [Krugman's core–periphery model](krugman-core-periphery-model.md), with the natural parameters $\phi = T^{1-\sigma}$, $x = (1 - \mu)/(1 + \mu)$ and $\theta = \mu\sigma/(\sigma - 1)$ of [the natural state space](natural-state-space.md), call an interior steady state $\lambda_0$ *unstable* if there is $\varepsilon > 0$ with $v_1 - v_2 < 0$ on $(\lambda_0 - \varepsilon, \lambda_0)$ and $v_1 - v_2 > 0$ on $(\lambda_0, \lambda_0 + \varepsilon)$, and *stable* if the opposite signs hold. Under the law of motion $\dot\lambda = \gamma\lambda(1 - \lambda)(v_1 - v_2)$, nearby states then move away from, or towards, $\lambda_0$. *(These sign definitions are this page's.)*

**Theorem.**

1. *(Sustain condition.)* At $\lambda = 0$, $v_1 \le v_2$ if and only if $(1 + x)\phi^{1-\theta} - \phi^2 - x \ge 0$, and $v_1 < v_2$ if and only if the inequality is strict.
2. *(Break point.)* Suppose $\theta < 1$ (no black hole) and put $\phi^{\mathrm{break}} = x(1 - \theta)/(1 + \theta) \in (0, 1)$. If $\phi > \phi^{\mathrm{break}}$ the symmetric steady state $\lambda = 1/2$ is unstable; if $\phi < \phi^{\mathrm{break}}$ it is stable.
3. *(The formulas at $\theta = 0$.)* If $\theta = 0$ is substituted in the sustain expression of part 1 and in $\phi^{\mathrm{break}}$, then for $\phi \in (0, 1)$ the sustain inequality holds if and only if $\phi \ge x$, and $\phi^{\mathrm{break}} = x$: both thresholds equal $x$.

**Proof.** (1) At $\lambda = 0$, by the [instantaneous-equilibrium page](instantaneous-equilibrium-exists-uniquely.md), $w_2 = 1$, $G_2 = 1$, $G_1^{1-\sigma} = \phi$ and $w_1^\sigma = (x + \phi^2)/(\phi(1 + x))$. Then $(v_1/v_2)^\sigma = w_1^\sigma(G_1^{1-\sigma})^{\mu\sigma/(\sigma-1)} = \phi^\theta(x + \phi^2)/(\phi(1 + x))$. This is $\le 1$, resp. $< 1$, exactly when $x + \phi^2 \le (1 + x)\phi^{1-\theta}$, resp. $<$.

(2) Let $Q$, $s(\cdot)$, $N$ and $c$ be as in [the closed form of the natural system](closed-form-of-the-natural-system.md), with these natural parameters ($0 < \theta < 1$). By [interior steady states in the natural state space](interior-steady-states-in-the-natural-state-space.md), $v_1 - v_2$ at $\lambda \in (0, 1)$ has the sign of $Q(\tilde s(\lambda))$, where $\tilde s = s \circ M$ is a continuous, strictly increasing bijection of $(0, 1)$ onto itself with $\tilde s(1/2) = 1/2$. Also $Q(1/2) = 0$ and $Q'(1/2) = N(1/2)/(ABCE)$ has the sign of $c$. With $F = (x + \phi^2)/(1 + x)$ we have $F + \phi = (\phi + x)(1 + \phi)/(1 + x)$ and $F - \phi = (x - \phi)(1 - \phi)/(1 + x)$. So $c > 0$ if and only if $\theta(\phi + x) > x - \phi$, that is $\phi > \phi^{\mathrm{break}}$, and $c < 0$ if and only if $\phi < \phi^{\mathrm{break}}$. If $Q'(1/2) > 0$, then $Q < 0$ just left of $1/2$ and $Q > 0$ just right, and pulling back by $\tilde s$ gives instability. If $Q'(1/2) < 0$ the signs reverse. $\phi^{\mathrm{break}} \in (0, 1)$ because $0 < x < 1$ and $0 < \theta < 1$.

(3) $(1 + x)\phi - \phi^2 - x = (1 - \phi)(\phi - x)$, and $x(1 - 0)/(1 + 0) = x$.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)
- [The natural state space of the core–periphery model](natural-state-space.md)

## Proof depends on

- [Existence, uniqueness and continuity of the instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md)
- [Closed form of the natural system and the number of its steady states](closed-form-of-the-natural-system.md)
- [Interior steady states in the natural state space](interior-steady-states-in-the-natural-state-space.md)
- [The mobile-expenditure ratio is an increasing bijection](mobile-expenditure-ratio-is-increasing.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 4.3, pp. 221–223: the sustain set (37)–(39) and the sustain equation (40); the break set (41), the linearization (42)–(43) and $\phi^{\mathrm{break}} = x(1 - \theta)/(1 + \theta)$ (44) ("The symmetric steady-state is unstable whenever $\phi \ge \phi^{\mathrm{break}}$"); Section 4.4, Proposition 4, p. 225. **Disclosures:** stability and instability are defined here by the sign pattern of $v_1 - v_2$. Part 2 uses the closed form instead of the source's linearization (42)–(43), and leaves the case $\phi = \phi^{\mathrm{break}}$ open. Part 3 is a statement about the formulas (40) and (44) at $\theta = 0$, as in Proposition 4; in this model $\theta > 0$, and the models with $\theta = 0$ that the source mentions are not set up there. The source's Lemma 5 (compactness of the sustain set, a unique root of (40)) and its ranking $\phi^{\mathrm{sust}} \le \phi^{\mathrm{break}}$ are not stated. Read in the published version.

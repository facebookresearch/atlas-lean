# Behavior near the symmetric steady state

In [Krugman's core–periphery model](krugman-core-periphery-model.md), suppose the no-black-hole condition $\theta = \mu\sigma/(\sigma - 1) < 1$ holds, and let $\phi$, $x$, $F = (x + \phi^2)/(1 + x)$, $Q$ and $c$ be as in [the closed form of the natural system](closed-form-of-the-natural-system.md), with $\phi^{\mathrm{break}} = x(1 - \theta)/(1 + \theta)$. For $\lambda \in (0, 1)$ let $\Delta_j = G_j^{1-\sigma}$ at the [instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md), and put

$$t(\lambda) = \frac{\Delta_1/\Delta_2 - \phi}{1 - \phi\Delta_1/\Delta_2}, \qquad r(t) = \frac{t\phi + F}{\phi + tF}.$$

**Theorem.**

1. For every $\lambda \in (0, 1)$, with $t = t(\lambda)$: $w_1/w_2 = r(t)^{1/\sigma}$, $\lambda/(1 - \lambda) = t\,r(t)^{(\sigma-1)/\sigma}$, and the mobile-expenditure ratio is $M(\lambda) = t\,r(t)$. The map $t(\cdot)$ is a continuous, strictly increasing bijection of $(0, 1)$ onto $(0, \infty)$ with $t(1/2) = 1$.
2. *(Lemma 2(b).)* $M$ is differentiable at $\lambda = 1/2$, and

    $$M'(1/2) = \frac{8\sigma\phi(1 + x)}{\phi^2 + (2\sigma - 1)(1 + x)\phi + x} > 0.$$

3. $v_1 - v_2$ is differentiable in $\lambda$ at $1/2$, and its derivative there is positive if $\phi > \phi^{\mathrm{break}}$, negative if $\phi < \phi^{\mathrm{break}}$, and zero if $\phi = \phi^{\mathrm{break}}$.

**Proof.** (1) Fix $\lambda$ and write $\Lambda = \lambda/(1 - \lambda)$, $\omega = w_1/w_2$ and $t = t(\lambda)$. Dividing the price-index equations by $(1 - \lambda)w_2^{1-\sigma}$ gives $\Delta_1/\Delta_2 = (\Lambda\omega^{1-\sigma} + \phi)/(\phi\Lambda\omega^{1-\sigma} + 1)$. The map $z \mapsto (z + \phi)/(\phi z + 1)$ has inverse $\Delta \mapsto (\Delta - \phi)/(1 - \phi\Delta)$, so $t = \Lambda\omega^{1-\sigma}$. By [the natural state space](natural-state-space.md), the natural variables at $\lambda$ are the unique solution of (26) at $\eta = M(\lambda)$, and in this model $q\Delta^{-\theta} = \omega^\sigma$ (proof of part 1 there). The computation in the proof of part 1 of the closed-form page gives $q\Delta^{-\theta} = r(t)$. Hence $\omega = r(t)^{1/\sigma}$, $\Lambda = t\omega^{\sigma-1} = t\,r(t)^{(\sigma-1)/\sigma}$, and $M(\lambda) = \Lambda\omega = t\,r(t)$. Next, $t(\lambda) = \tilde s/(1 - \tilde s)$ with $\tilde s = s(M(\lambda))$. As in [break and sustain points](break-and-sustain-points.md), $\lambda \mapsto s(M(\lambda))$ is a continuous, strictly increasing bijection of $(0, 1)$ onto itself, fixing $1/2$.

(2) By (1), $\lambda = g(t(\lambda))$ with $g(t) = \Lambda(t)/(1 + \Lambda(t))$ and $\Lambda(t) = t\,r(t)^{(\sigma-1)/\sigma}$. Since $d\ln r/d\ln t = t\phi/(t\phi + F) - tF/(\phi + tF)$, which equals $(\phi - F)/(\phi + F)$ at $t = 1$, we get $\Lambda(1) = 1$ and

$$\Lambda'(1) = 1 + \frac{\sigma - 1}{\sigma}\cdot\frac{\phi - F}{\phi + F} = \frac{(2\sigma - 1)\phi + F}{\sigma(\phi + F)} =: \beta > 0, \qquad g'(1) = \beta/4.$$

For $\lambda \ne 1/2$, $t(\lambda) \ne 1$, and $(t(\lambda) - 1)/(\lambda - 1/2) = (t(\lambda) - 1)/(g(t(\lambda)) - g(1))$. As $\lambda \to 1/2$, $t(\lambda) \to 1$ by continuity, so this quotient tends to $1/g'(1) = 4/\beta$. Hence $t'(1/2) = 4/\beta$. With $m(t) = t\,r(t)$ we have $m'(1) = 1 + (\phi - F)/(\phi + F) = 2\phi/(\phi + F)$, so by the chain rule $M'(1/2) = m'(1)\,t'(1/2) = 8\sigma\phi/\bigl((2\sigma - 1)\phi + F\bigr)$. Substituting $F$ gives the displayed value.

(3) For $\lambda \in (0, 1)$, $(v_1/v_2)^\sigma = q(M(\lambda)) = \exp Q(\tilde s(\lambda))$ with $\tilde s = t/(1 + t)$ (part 1 of the closed-form page). Hence $v_1 - v_2 = v_2(\lambda)\bigl[\exp\bigl(Q(\tilde s(\lambda))/\sigma\bigr) - 1\bigr]$. By (2), $\tilde s$ is differentiable at $1/2$ with $\tilde s'(1/2) = t'(1/2)/4 = 1/\beta > 0$. The bracket vanishes at $1/2$ because $Q(1/2) = 0$, and $v_2$ is continuous. So the product rule gives the derivative $v_2(1/2)\,Q'(1/2)/(\sigma\beta)$, which has the sign of $Q'(1/2)$, that is of $c$. As computed in the proof of part 2 of the break-and-sustain page, $c$ is a positive multiple of $\theta(\phi + x) - (x - \phi)$. This is positive, negative or zero exactly when $\phi$ is greater than, less than or equal to $\phi^{\mathrm{break}}$.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)
- [Closed form of the natural system and the number of its steady states](closed-form-of-the-natural-system.md)

## Proof depends on

- [Existence, uniqueness and continuity of the instantaneous equilibrium](instantaneous-equilibrium-exists-uniquely.md)
- [The natural state space of the core–periphery model](natural-state-space.md)
- [Closed form of the natural system and the number of its steady states](closed-form-of-the-natural-system.md)
- [Break and sustain points of the core–periphery model](break-and-sustain-points.md)

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Lemma 2(b), p. 215, with its proof in Appendix 1, pp. 231–232 (the linearization (52) at the symmetric steady state and the value (53), "unambiguously positive"); the break set (41) and the linearization (42)–(43), pp. 222–223. **Derived:** part 1 (an explicit parametrization of the instantaneous equilibrium by $t$) is this page's. Part 2 derives $M'(1/2)$ from it rather than from the linearization; the source's (53) has the same denominator. Part 3 makes differentiability of $v_1 - v_2$ at the symmetric point explicit. The page assumes $\theta < 1$, which the closed-form page uses. Read in the published version.

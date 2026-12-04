# Staggered real wage setting

In the [New Keynesian economy with a nonproduced input](new-keynesian-economy-with-a-nonproduced-input.md), replace the real wage rule by staggered
real wage setting with full indexation. Each period a fraction $1 - \gamma$ of workers, $\gamma \in (0, 1)$, resets its real wage, so that

$$w_t = \gamma w_{t-1} + (1-\gamma)w^*_t,$$

and, to first order and up to a constant, newly set wages satisfy

$$w^*_t = \beta\gamma\,\mathbb{E}_tw^*_{t+1} + \frac{1 - \beta\gamma}{1 + \epsilon_w\varphi}\bigl(mrs_t + \epsilon_w\varphi w_t\bigr),$$

where $\epsilon_w > 0$ is the wage elasticity of demand for an individual worker's labour. Lower-case letters are log deviations, constants are dropped,
and $\mathbb{E}_t$ is the conditional expectation on a filtered probability space. Let

$$\Phi = \frac{(1 + \epsilon_w\varphi)\gamma}{1 + \gamma[\epsilon_w\varphi(1+\beta) + \beta\gamma]},\qquad \Lambda = \frac{(1 - \beta\gamma)(1-\gamma)}{1 + \gamma[\epsilon_w\varphi(1+\beta) + \beta\gamma]} .$$

1. $\Phi(1 + \beta) + \Lambda = 1$, and the aggregate real wage satisfies

    $$w_t = \Phi w_{t-1} + \Phi\beta\,\mathbb{E}_tw_{t+1} + \Lambda\,mrs_t .$$

2. Let $w_1 = mrs_1 = mpn_1$ be the first-best wage and let $w_2$, $mrs_2$ be the second-best (flexible-price) values, which satisfy part 1. Write $\tilde w = w_1 - w_2$,
    $\widetilde{mrs} = mrs_1 - mrs_2$, $\tilde y = y_1 - y_2$ and $z_t = (1+\beta)w_{1,t} - w_{1,t-1} - \beta\mathbb{E}_tw_{1,t+1}$. Then

    $$\tilde w_t = \Phi\tilde w_{t-1} + \Phi\beta\,\mathbb{E}_t\tilde w_{t+1} + \Lambda\widetilde{mrs}_t + \Phi z_t .$$

    With $\tilde w = -\frac{\alpha}{1-\alpha}\tilde y$ and $\widetilde{mrs} = \bigl(1 + \frac{\varphi}{1-\alpha}\bigr)\tilde y$, this becomes

    $$\tilde y_t = \alpha\Phi\Upsilon\tilde y_{t-1} + \alpha\beta\Phi\Upsilon\,\mathbb{E}_t\tilde y_{t+1} - (1-\alpha)\Phi\Upsilon z_t,\qquad \Upsilon = \frac{1}{\alpha + \Lambda(1 - \alpha + \varphi)} .$$

3. Real marginal cost relative to its flexible-price value, $mc + \mu_p = (w - w_2) + \frac{\alpha}{1-\alpha}(y - y_2)$, satisfies

    $$(mc + \mu_p)_t = \Phi(mc + \mu_p)_{t-1} + \Phi\beta\,\mathbb{E}_t(mc + \mu_p)_{t+1} + f_t,$$

    where

    $$f_t = \Bigl[\Lambda\Bigl(1 + \frac{\varphi}{1-\alpha}\Bigr) + \frac{\alpha}{1-\alpha}\Bigr](y_t - y_{2,t}) - \frac{\Phi\alpha}{1-\alpha}(y_{t-1} - y_{2,t-1}) - \frac{\Phi\beta\alpha}{1-\alpha}\mathbb{E}_t(y_{t+1} - y_{2,t+1}) .$$

*Proof.*

*Part 1.* From the aggregate law, $w^*_t = (w_t - \gamma w_{t-1})/(1-\gamma)$ and $\mathbb{E}_tw^*_{t+1} = (\mathbb{E}_tw_{t+1} - \gamma w_t)/(1-\gamma)$. Substituting into the reset rule and solving for $w_t$:
the coefficient of $w_t$ becomes

$$1 + \beta\gamma^2 - \frac{(1-\beta\gamma)(1-\gamma)\epsilon_w\varphi}{1 + \epsilon_w\varphi} .$$

Multiplied by $1 + \epsilon_w\varphi$, this equals $1 + \gamma[\epsilon_w\varphi(1+\beta) + \beta\gamma]$, which gives
$\Phi$ and $\Lambda$. The identity is

$$(1 + \epsilon_w\varphi)\gamma(1+\beta) + (1 - \beta\gamma)(1-\gamma) = 1 + \gamma[\epsilon_w\varphi(1+\beta) + \beta\gamma] .$$

*Part 2.* By part 1's identity,

$$w_1 - \Phi w_{1,-1} - \Phi\beta\,\mathbb{E}w_{1,+1} - \Lambda mrs_1 = \Phi z ,$$

since $mrs_1 = w_1$. Subtracting part 1 for $w_2$ gives the first recursion. The
expressions for $\tilde w$ and $\widetilde{mrs}$ follow from $mpn = \alpha(m - n)$ and $mrs = \alpha m + (1 - \alpha + \varphi)n + \xi$, up to constants, with the same $m$ and $\xi$. Substituting them
and solving for $\tilde y_t$ gives the second recursion.

*Part 3.*

- *Marginal cost.* $mc = w - \alpha(m - n) + \text{const}$ gives the expression for $mc + \mu_p$.
- *Wage gap.* Subtracting part 1 for $w_2$ from part 1 for $w$, with $mrs - mrs_2 = (1 + \varphi/(1-\alpha))(y - y_2)$, gives the same recursion for $w - w_2$ with forcing term
    $\Lambda(1 + \varphi/(1-\alpha))(y - y_2)$.

- *Combining.* Adding $\frac{\alpha}{1-\alpha}$ times the output gap to both sides, and collecting its lagged and expected terms, gives $f$.

The symbolic identities in parts 1 and 2 were checked. $\square$

So when $\gamma > 0$, $\Phi > 0$, and the gap between first- and second-best output responds to the shocks through $z$, which depends on $\Delta m$ and
$\Delta\xi$. The source states these results in its Appendix B, together with an operator form of the implied inflation equation that is not stated here. The
reset rule is taken from the source as given. The proofs are this page's own.

## Depends on

- [New Keynesian economy with a nonproduced input](new-keynesian-economy-with-a-nonproduced-input.md)

## Proof depends on

None.

## Sources

- O. Blanchard and J. Galí, "Real wage rigidities and the New Keynesian model", *Journal of Money, Credit and Banking* 39(s1):35–65, 2007, <https://doi.org/10.1111/j.1538-4616.2007.00015.x>, Appendix B, equations (B1)–(B2) and footnote 25 (printed pp.60–62).

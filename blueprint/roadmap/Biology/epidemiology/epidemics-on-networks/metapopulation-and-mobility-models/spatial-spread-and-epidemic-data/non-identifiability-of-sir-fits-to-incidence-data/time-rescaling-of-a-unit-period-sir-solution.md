# Time rescaling of a unit-period SIR solution

This page concerns the SIR model written with the basic reproduction number $\rho$ and the mean infectious period $\tau$. It asks what a time shift and a time dilation do to a solution with $\tau = 1$, and to the total mass, mean time and spread of its incidence.

**Model.** With $\rho = \beta\tau$ the basic reproduction number, $\beta$ the average infectiousness per unit of time per person, and $\tau > 0$ the mean infectious period, consider

$$
S' = -\frac{\rho S I}{\tau}, \qquad I' = \frac{\rho S I - I}{\tau}, \qquad S(-\infty) = 1,
$$

on the whole time line, where $S$ and $I$ are the susceptible and infected fractions of the population. The incidence is $-S'$. For an integrable function $f \ge 0$ on $\mathbb{R}$, its total mass is $A_f = \int_{\mathbb{R}} f(t)\,dt \in (0,\infty)$, its mean time is $\mu_f = \frac{1}{A_f}\int_{\mathbb{R}} t f(t)\,dt$, and its standard deviation is $\sigma_f = \bigl(\frac{1}{A_f}\int_{\mathbb{R}} (t-\mu_f)^2 f(t)\,dt\bigr)^{1/2}$.

**Lemma.** Fix $\rho$. If $(S, I)$ solves the model with $\tau = 1$ and $-S'$ has mean time $0$, then for every $a > 0$ and $\mu \in \mathbb{R}$, $(S, I)\bigl(\tfrac{t - \mu}{a}\bigr)$ solves the model with $\tau = a$; the incidence keeps its total mass, has mean time $\mu$, and has standard deviation multiplied by $a$.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

By the chain rule, $\frac{d}{dt}S\bigl(\frac{t-\mu}{a}\bigr) = \frac{1}{a}S'\bigl(\frac{t-\mu}{a}\bigr)$, so the rescaled pair satisfies the equations with $\tau = a$, and the condition $S(-\infty) = 1$ is kept. Changing the time scale only stretches time, and the solution on $(-\infty, \infty)$ can be shifted freely. The change of variables $t = a x + \mu$ in the integrals that define the total mass, the mean time and the standard deviation gives the statements about the incidence.

## Sources

- B. Shayak, Sana Jahedi and James A. Yorke, "Ambiguity in identifying parameters of an SIR model when fitting epidemic incidence data", *Mathematical Biosciences and Engineering* 23 (2026), 913–939, <https://doi.org/10.3934/mbe.2026036>. Preprint version: arXiv:2404.04181 (2024), Proposition 1, <https://doi.org/10.48550/arXiv.2404.04181>.

# SIR good fits exist for every R0 above one

This page asks whether matching the total number of cases, the mean time and the standard deviation of an observed incidence curve with the single-group SIR model can determine the model's basic reproduction number $\rho$.

**Model.** With $\rho = \beta\tau$ the basic reproduction number (also written $\mathcal{R}_0$), $\beta$ the average infectiousness per unit of time per person, and $\tau > 0$ the mean infectious period, consider

$$
S' = -\frac{\rho S I}{\tau}, \qquad I' = \frac{\rho S I - I}{\tau}, \qquad S(-\infty) = 1,
$$

on the whole time line, where $S$ and $I$ are the susceptible and infected fractions of the population; the incidence is $-S'$ and the final size depends only on $\rho$. For an integrable function $f \ge 0$ on $\mathbb{R}$, its total mass is $A_f = \int_{\mathbb{R}} f(t)\,dt \in (0,\infty)$, its mean time is $\mu_f = \frac{1}{A_f}\int_{\mathbb{R}} t f(t)\,dt$, and its standard deviation is $\sigma_f = \bigl(\frac{1}{A_f}\int_{\mathbb{R}} (t-\mu_f)^2 f(t)\,dt\bigr)^{1/2} \in (0,\infty)$. A *target triple* $(A_f, \mu_f, \sigma_f)$ prescribes the total number of cases, the mean time and the standard deviation of an observed incidence curve $f$. A function $A\cdot(-S'(t))$ is a *good fit* to the triple if its total mass, mean time and standard deviation equal $A_f$, $\mu_f$ and $\sigma_f$.

**Theorem.** For every target triple and every $\rho > 1$ there exist a scale $A > 0$, an infectious period $\tau > 0$, and a solution with that $\rho$ and $\tau$ whose scaled incidence $A\cdot(-S_1')$ is a good fit, where $(S_1, I_1)$ denotes that solution.

## Depends on

None.

## Proof depends on

- [Time rescaling of a unit-period SIR solution](time-rescaling-of-a-unit-period-sir-solution.md)
- [Final-size equation (Kermack–McKendrick 1927)](../../../../sir-seir-and-sis-models/kermack-mckendrick-sir-model/final-size-eq.md)

## Proof sketch

The source proves this for each $\rho$ for which the model with $\tau = 1$ has a nonconstant solution whose incidence has mean time $0$; such a solution exists for every $\rho > 1$. Indeed the disease-free state $(1,0)$ then has the unstable eigenvalue $\rho - 1$, its one-dimensional unstable manifold gives a nonconstant solution with $S(-\infty) = 1$, its incidence decays exponentially as $t \to -\infty$ (rate $\rho - 1$) and as $t \to +\infty$ (rate $1 - \rho S(\infty) > 0$), so it has finite mean and standard deviation, and a time shift makes the mean $0$.

Given such a solution, with $\sigma_1$ the standard deviation of its incidence, take $\tau = \sigma_f / \sigma_1$ and $(S_1, I_1)(t) = (S, I)\bigl(\frac{t - \mu_f}{\tau}\bigr)$; by the time-rescaling lemma its incidence has mean time $\mu_f$ and standard deviation $\sigma_f$. Then $A = A_f / \int_{\mathbb{R}} (-S_1'(t))\,dt$ gives total mass $A_f$.

Writing the model with $\rho$ and $\tau$ separates shape from time scale: changing $\tau$ only stretches time, and the solution on $(-\infty, \infty)$ can be shifted freely, so two of the three summary statistics (mean time and spread) are adjusted by a time translation and a dilation, and the third (size) by the reporting factor $A$, which absorbs under-ascertainment or population size. None of these touches $\rho$. Hence matching mean, spread and size of an outbreak puts no constraint on $\mathcal{R}_0$. Fitting summary features of a single outbreak therefore leaves $\mathcal{R}_0$ undetermined, and estimates of it from such fits reflect the details of curve shape or prior choices rather than the three dominant characteristics of the data.

## Sources

- B. Shayak, Sana Jahedi and James A. Yorke, "Ambiguity in identifying parameters of an SIR model when fitting epidemic incidence data", *Mathematical Biosciences and Engineering* 23 (2026), 913–939, <https://doi.org/10.3934/mbe.2026036>. Preprint version: arXiv:2404.04181 (2024), Theorem 1, <https://doi.org/10.48550/arXiv.2404.04181>.

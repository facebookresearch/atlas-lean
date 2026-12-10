# Multigroup SIR good fits for every target triple

This page asks which parameter choices of the $N$-group SIR model let the scaled incidence of a solution match the total number of cases, the mean time and the standard deviation of an observed incidence curve.

**Model.** The population is split into $N$ groups, and $p_i > 0$ is the fraction of the total population in group $i$, so $\sum_i p_i = 1$. $S_i$ and $I_i$ are the susceptible and infectious fractions of group $i$, $\tau_i > 0$ is the mean duration of infectiousness in group $i$, and $\rho_{ij} > 0$ is the number of people in group $i$ who will be potentially infected by an infected person in group $j$. The $N$-group model is

$$
S_i' = -S_i\sum_{j=1}^N \frac{\rho_{ij}}{\tau_j} I_j, \qquad I_i' = S_i\sum_{j=1}^N \frac{\rho_{ij}}{\tau_j}I_j - \frac{I_i}{\tau_i}, \qquad S_i(-\infty) = 1, \quad i = 1, \dots, N,
$$

on the whole time line, and its incidence is $-\sum_i p_i S_i'$. For an integrable function $g \ge 0$ on $\mathbb{R}$, its total mass is $A_g = \int_{\mathbb{R}} g(t)\,dt$, its mean time is $\mu_g = \frac{1}{A_g}\int_{\mathbb{R}} t g(t)\,dt$, and its standard deviation is $\sigma_g = \bigl(\frac{1}{A_g}\int_{\mathbb{R}} (t-\mu_g)^2 g(t)\,dt\bigr)^{1/2}$. A *target triple* $(A_f, \mu_f, \sigma_f)$ prescribes the total number of cases, the mean time and the standard deviation of an observed incidence curve $f$. For $A > 0$, the function $g = -A\sum_i p_i S_i'$ is a *good fit* to the triple if its total mass, mean time and standard deviation equal $A_f$, $\mu_f$ and $\sigma_f$. Rescaling a solution with a factor $\phi > 0$ means passing to a solution of the model with the same $(\rho_{ij})$ and the periods $\phi\tau_1, \dots, \phi\tau_N$.

**Theorem.** For the $N$-group model, any nonconstant solution whose incidence has finite mean and standard deviation can be rescaled (a common factor $\phi$ on all $\tau_j$, a time shift and an amplitude $A$) to fit any target triple, so the good fits form an $N^2$-dimensional family indexed by the matrix $(\rho_{ij})$.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Let $\mu_0$ and $\sigma_0$ be the mean time and the standard deviation of the incidence of the given solution, and take $\phi = \sigma_f / \sigma_0$. The pair $(\vec S, \vec I)(t/\phi)$ solves the model with periods $\phi\tau_1, \dots, \phi\tau_N$, and its incidence has mean time $\mu_0\phi$ and standard deviation $\sigma_f$. A time shift by $\mu_f - \mu_0\phi$ moves the mean time to $\mu_f$, and the amplitude $A$ equal to $A_f$ divided by the total mass of the shifted incidence gives total mass $A_f$.

## Sources

- B. Shayak, Sana Jahedi and James A. Yorke, "Ambiguity in identifying parameters of an SIR model when fitting epidemic incidence data", *Mathematical Biosciences and Engineering* 23 (2026), 913–939, <https://doi.org/10.3934/mbe.2026036>. Preprint version: arXiv:2404.04181 (2024), Theorem 2, <https://doi.org/10.48550/arXiv.2404.04181>.

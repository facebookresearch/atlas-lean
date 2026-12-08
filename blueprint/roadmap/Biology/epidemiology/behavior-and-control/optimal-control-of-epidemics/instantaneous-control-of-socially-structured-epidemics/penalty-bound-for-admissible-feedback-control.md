# Penalty bound for admissible feedback control

This page concerns the instantaneous feedback-controlled SIR model with social structure. It asks how large the control penalty must be so that the controlled contact rates never become negative.

**Model.** Individuals carry a social feature $a \in \Lambda$ (for example age). The densities $s(a,t)$, $i(a,t)$, $r(a,t)$ are normalized so the population has total mass $1$, with interaction kernel $\beta \ge 0$ and recovery rate $\gamma(a) \ge 0$. Let $I(t) = \int_\Lambda i(a, t)\, da$, let $\psi\colon [0, 1] \to \mathbb{R}_+$ be an increasing "perception" function of the infected total with derivative $\psi'$, and let $\kappa(a, a_*, t) > 0$ be the control penalty. The feedback-controlled model is

$$\partial_t s = -s(a,t)\int_\Lambda \Big(\beta(a, a_*) - \frac{s(a, t)\, i(a_*, t)\, \psi'(I(t))}{\kappa(a, a_*, t)}\Big)\, i(a_*, t)\, da_*, \qquad \partial_t i = -\partial_t s - \gamma(a) i, \qquad \partial_t r = \gamma(a) i,$$

and its effective kernel is the expression in the large parentheses. Let $s_0(a) = s(a, 0)$ be the initial susceptible density.

**Proposition.** If $\beta(a, a_*) \ge \delta > 0$ and $\psi'$ is nondecreasing, the effective kernel stays nonnegative (so each $s(a, \cdot)$ is nonincreasing) provided

$$\delta\,\kappa(a, a_*, t) \ge s_0(a)\, \bar i(a_*)\, \psi'(\bar I) \quad \text{for all } (a, a_*),$$

where $\bar i(a_*)$ and $\bar I$ are the peak values of $i(a_*, \cdot)$ and $I$.

## Expansion

The proof bounds $s(a,t) \le s_0(a)$, $i(a_*,t) \le \bar i(a_*)$ and $\psi'(I(t)) \le \psi'(\bar I)$. The bound is a consistency condition, since the peaks are those of the controlled solution.

## Sources

- G. Albi, L. Pareschi, M. Zanella, "Control with uncertain data of socially structured compartmental epidemic models", *Journal of Mathematical Biology* 82 (2021) 63, Proposition 1 (Eq. (14)). <https://doi.org/10.1007/s00285-021-01617-y> (PMC8141280).

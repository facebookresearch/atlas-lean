# Competitive exclusion in self-cycling fermentors

This page is about several microbial species that compete for one limiting nutrient in a nutrient-driven self-cycling fermentor (SCF). It asks what happens to a species whose net growth rate is lower than that of another species at every nutrient level that a decanting cycle passes through.

**Model.** In a self-cycling fermentor, $n$ microbial populations $x_j$ consume one limiting nutrient $s$. Between decanting events,

$$\dot s = -\sum_{j=1}^n x_j f_j(s), \qquad \dot x_j = x_j\bigl(f_j(s) - d_j\bigr), \qquad s(t) \ne \bar s,$$

and whenever the nutrient falls to the trigger level $\bar s$ a fraction $r \in (0,1)$ of the medium is replaced by fresh medium at concentration $s^{\mathrm{in}} > \bar s > 0$:

$$s(t^+) = r s^{\mathrm{in}} + (1-r)\, s(t^-), \qquad x_j(t^+) = (1-r)\, x_j(t^-), \qquad s(t^-) = \bar s.$$

Here $z(t^-)$ and $z(t^+)$ are the left and right limits of a quantity $z$ at time $t$. Yields are scaled to $1$. The $d_j \ge 0$ are decay rates. Each $f_j$ is $C^1$, non-decreasing, with $f_j(0) = 0$. Let $\bar s^+ = r s^{\mathrm{in}} + (1-r)\bar s$, the nutrient level just after an impulse. Let $\lambda_j$ be the break-even concentration, $f_j(\lambda_j) = d_j$, and $\lambda_{\max} = \max_j\lambda_j$, and assume the technical condition

$$\mu_{\min} := \int_{\bar s}^{\lambda_{\max}}\frac{\min_j\big(f_j(s) - d_j\big)}{\min_j f_j(s)}\,ds + \int_{\lambda_{\max}}^{\bar s^+}\frac{\min_j\big(f_j(s) - d_j\big)}{\max_j f_j(s)}\,ds > 0,$$

where $\min_j$ and $\max_j$ are taken over $j = 1, \dots, n$ at each fixed $s$. Start from $s(0) = \bar s^+$. Fix two species $j \ne k$, with $x_j(0) > 0$.

**Proposition.** If $f_j(s) - d_j > f_k(s) - d_k$ for all $s \in (\bar s, \bar s^+)$, then $x_k \to 0$ as $t \to \infty$.

So coexistence of two species requires their curves $f_j - d_j$ and $f_k - d_k$ to cross between $\bar s$ and $\bar s^+$, unlike the chemostat, where competitive exclusion holds.

## Sources

- Stacey R. Smith, Tyler Meadows and Gail S.K. Wolkowicz, "Competition in the nutrient-driven self-cycling fermentation process", *Nonlinear Analysis: Hybrid Systems* 54 (2024), 101519, <https://doi.org/10.1016/j.nahs.2024.101519>. Preprint version: arXiv:2405.08735 (2024), Proposition 3, <https://doi.org/10.48550/arXiv.2405.08735>.

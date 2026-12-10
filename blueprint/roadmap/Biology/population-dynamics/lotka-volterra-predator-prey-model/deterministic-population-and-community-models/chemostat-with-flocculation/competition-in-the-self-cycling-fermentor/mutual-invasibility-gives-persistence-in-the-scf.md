# Mutual invasibility gives persistence in the SCF

This page is about two microbial species that compete for one limiting nutrient in a nutrient-driven self-cycling fermentor (SCF). It asks when both species survive in the long run. The answer uses the stability of each single-species cycle against a small population of the other species.

**Model.** In a self-cycling fermentor, two microbial populations $x_1, x_2$ consume one limiting nutrient $s$. Between decanting events,

$$\dot s = -\sum_{j=1}^2 x_j f_j(s), \qquad \dot x_j = x_j\bigl(f_j(s) - d_j\bigr), \qquad s(t) \ne \bar s,$$

and whenever the nutrient falls to the trigger level $\bar s$ a fraction $r \in (0,1)$ of the medium is replaced by fresh medium at concentration $s^{\mathrm{in}} > \bar s > 0$:

$$s(t^+) = r s^{\mathrm{in}} + (1-r)\, s(t^-), \qquad x_j(t^+) = (1-r)\, x_j(t^-), \qquad s(t^-) = \bar s.$$

Here $z(t^-)$ and $z(t^+)$ are the left and right limits of a quantity $z$ at time $t$, and $j = 1, 2$. Yields are scaled to $1$. The $d_j \ge 0$ are decay rates. Each $f_j$ is $C^1$, non-decreasing, with $f_j(0) = 0$. Let $\bar s^+ = r s^{\mathrm{in}} + (1-r)\bar s$ and $\mu_j = \int_{\bar s}^{\bar s^+} \bigl(1 - d_j/f_j(s)\bigr)\,ds$, the net growth of species $j$ over one cycle when alone. Let $\lambda_j$ be the break-even concentration, $f_j(\lambda_j) = d_j$, and $\lambda_{\max} = \max_j\lambda_j$, and assume the technical condition

$$\mu_{\min} := \int_{\bar s}^{\lambda_{\max}}\frac{\min_j\big(f_j(s) - d_j\big)}{\min_j f_j(s)}\,ds + \int_{\lambda_{\max}}^{\bar s^+}\frac{\min_j\big(f_j(s) - d_j\big)}{\max_j f_j(s)}\,ds > 0,$$

where $\min_j$ and $\max_j$ are taken over $j = 1, 2$ at each fixed $s$. This condition implies every $\mu_j > 0$, and it is stronger than $\min_j\mu_j > 0$. Start from $s(0) = \bar s^+$.

**Single-species orbits and multipliers.** Since $\mu_j > 0$, when species $j$ is alone the system has a unique nontrivial periodic orbit with one impulse per period ([Global stability of the SCF single-species cycle](global-stability-of-the-scf-single-species-cycle.md)). Call it the species-$j$ orbit. Its Floquet multipliers are the eigenvalues of the linearization, about that orbit, of the one-period map of the impulsive system in $(s, x_1, x_2)$ (impulsive Floquet theory). Under $\mu_{\min} > 0$, each single-species orbit has Floquet multipliers $1$, $1-r$ and a third one $\Lambda_{jk}$ (orbit of species $j$, invader $k$, with $j \ne k$).

**Theorem.** Let $n = 2$, assume $\mu_{\min} > 0$ and start from $s(0) = \bar s^+$. If $|\Lambda_{12}| > 1$ and $|\Lambda_{21}| > 1$, every solution with $x_1(0), x_2(0) > 0$ is persistent: $\liminf_{t\to\infty} x_1(t) > 0$ and $\liminf_{t\to\infty} x_2(t) > 0$.

## Proof sketch

Persistence follows from uniform persistence arguments once both boundary orbits are unstable.

## Sources

- Stacey R. Smith, Tyler Meadows and Gail S.K. Wolkowicz, "Competition in the nutrient-driven self-cycling fermentation process", *Nonlinear Analysis: Hybrid Systems* 54 (2024), 101519, <https://doi.org/10.1016/j.nahs.2024.101519>. Preprint version: arXiv:2405.08735 (2024), Theorem 1, <https://doi.org/10.48550/arXiv.2405.08735>.

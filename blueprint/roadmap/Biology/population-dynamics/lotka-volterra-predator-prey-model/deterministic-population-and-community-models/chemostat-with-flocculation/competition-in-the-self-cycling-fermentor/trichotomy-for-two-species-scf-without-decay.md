# Trichotomy for two-species SCF without decay

This page is about two microbial species without decay that compete for one limiting nutrient in a nutrient-driven self-cycling fermentor (SCF). The system is restricted to the set where nutrient plus biomass equals the feed concentration. The page asks which long-term outcomes are possible there.

**Model.** In a self-cycling fermentor, two microbial populations $x_1, x_2$ consume one limiting nutrient $s$. Between decanting events,

$$\dot s = -\sum_{j=1}^2 x_j f_j(s), \qquad \dot x_j = x_j\bigl(f_j(s) - d_j\bigr), \qquad s(t) \ne \bar s,$$

and whenever the nutrient falls to the trigger level $\bar s$ a fraction $r \in (0,1)$ of the medium is replaced by fresh medium at concentration $s^{\mathrm{in}} > \bar s > 0$:

$$s(t^+) = r s^{\mathrm{in}} + (1-r)\, s(t^-), \qquad x_j(t^+) = (1-r)\, x_j(t^-), \qquad s(t^-) = \bar s.$$

Here $z(t^-)$ and $z(t^+)$ are the left and right limits of a quantity $z$ at time $t$, and $j = 1, 2$. Yields are scaled to $1$. The $d_j \ge 0$ are decay rates. Each $f_j$ is $C^1$, non-decreasing, with $f_j(0) = 0$. Let $\bar s^+ = r s^{\mathrm{in}} + (1-r)\bar s$. Let $\lambda_j$ be the break-even concentration, $f_j(\lambda_j) = d_j$, and $\lambda_{\max} = \max_j\lambda_j$, and assume the technical condition

$$\mu_{\min} := \int_{\bar s}^{\lambda_{\max}}\frac{\min_j\big(f_j(s) - d_j\big)}{\min_j f_j(s)}\,ds + \int_{\lambda_{\max}}^{\bar s^+}\frac{\min_j\big(f_j(s) - d_j\big)}{\max_j f_j(s)}\,ds > 0,$$

where $\min_j$ and $\max_j$ are taken over $j = 1, 2$ at each fixed $s$. This condition implies that each species can survive alone and that the fermentor cycles indefinitely. Start from $s(0) = \bar s^+$.

**Reduced system.** When $d_1 = d_2 = 0$, solutions approach the set where $s + x_1 + x_2 = s^{\mathrm{in}}$ ([Mass conservation in the SCF without decay](mass-conservation-in-the-scf-without-decay.md)), and this set is invariant. On it $s = s^{\mathrm{in}} - x_1 - x_2$, and the system becomes the planar impulsive system

$$\dot x_j = x_j f_j\bigl(s^{\mathrm{in}} - x_1 - x_2\bigr) \ \text{ if } x_1 + x_2 \ne s^{\mathrm{in}} - \bar s, \qquad x_j(t^+) = (1-r)\, x_j(t^-) \ \text{ if } x_1(t^-) + x_2(t^-) = s^{\mathrm{in}} - \bar s,$$

on the strip $s^{\mathrm{in}} - \bar s^+ \le x_1 + x_2 \le s^{\mathrm{in}} - \bar s$. The species-$j$ orbit is the unique nontrivial periodic orbit with only species $j$ present ([Global stability of the SCF single-species cycle](global-stability-of-the-scf-single-species-cycle.md)). It lies in this set.

**Theorem.** Let $n = 2$, $d_1 = d_2 = 0$ and $\mu_{\min} > 0$. Restrict the system to the set where $s + x_1 + x_2 = s^{\mathrm{in}}$, and consider the solutions with $x_1(0) > 0$, $x_2(0) > 0$ and $s^{\mathrm{in}} - \bar s^+ \le x_1(0) + x_2(0) < s^{\mathrm{in}} - \bar s$. On that invariant set exactly one of the following holds: there is a periodic orbit with both species present and one impulse per period; all these solutions converge to the species-1 orbit; or all these solutions converge to the species-2 orbit.

## Proof sketch

The two-species system reduces to a planar impulsive system on a strip. The trichotomy follows from analysing the one-dimensional return map on the impulse section.

## Sources

- Stacey R. Smith, Tyler Meadows and Gail S.K. Wolkowicz, "Competition in the nutrient-driven self-cycling fermentation process", *Nonlinear Analysis: Hybrid Systems* 54 (2024), 101519, <https://doi.org/10.1016/j.nahs.2024.101519>. Preprint version: arXiv:2405.08735 (2024), Theorem 2, <https://doi.org/10.48550/arXiv.2405.08735>.

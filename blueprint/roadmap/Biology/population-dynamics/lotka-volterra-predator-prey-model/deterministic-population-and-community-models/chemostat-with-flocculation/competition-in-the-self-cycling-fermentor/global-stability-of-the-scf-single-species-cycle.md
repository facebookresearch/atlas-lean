# Global stability of the SCF single-species cycle

This page is about a nutrient-driven self-cycling fermentor (SCF) that holds one microbial species growing on one limiting nutrient. The tank is partly emptied and refilled each time the nutrient falls to a trigger level. The page asks what the long-term behaviour of the culture is and what the biomass is at each decanting event.

**Model.** In a self-cycling fermentor, $n$ microbial populations $x_j$ consume one limiting nutrient $s$. Between decanting events,

$$\dot s = -\sum_{j=1}^n x_j f_j(s), \qquad \dot x_j = x_j\bigl(f_j(s) - d_j\bigr), \qquad s(t) \ne \bar s,$$

and whenever the nutrient falls to the trigger level $\bar s$ a fraction $r \in (0,1)$ of the medium is replaced by fresh medium at concentration $s^{\mathrm{in}} > \bar s > 0$:

$$s(t^+) = r s^{\mathrm{in}} + (1-r)\, s(t^-), \qquad x_j(t^+) = (1-r)\, x_j(t^-), \qquad s(t^-) = \bar s.$$

Here $z(t^-)$ and $z(t^+)$ are the left and right limits of a quantity $z$ at time $t$. Yields are scaled to $1$. The $d_j \ge 0$ are decay rates. Each $f_j$ is $C^1$, non-decreasing, with $f_j(0) = 0$. Let $\bar s^+ = r s^{\mathrm{in}} + (1-r)\bar s$ and $\mu_\ell = \int_{\bar s}^{\bar s^+} \bigl(1 - d_\ell/f_\ell(s)\bigr)\,ds$, the net growth of species $\ell$ over one cycle when alone. Start from $s(0) = \bar s^+$. "Only species $\ell$ is present" means $x_\ell(0) > 0$ and $x_j(0) = 0$ for $j \ne \ell$. The times $t_k$ are the successive impulse times, where $s(t_k^-) = \bar s$.

**Proposition.** If only species $\ell$ is present and $\mu_\ell > 0$, there is a unique nontrivial periodic orbit, with one impulse per period, which is globally asymptotically stable; at impulses $x_\ell(t_k^-) = \mu_\ell / r$ and $x_\ell(t_k^+) = (1-r)\mu_\ell / r$.

## Sources

- Stacey R. Smith, Tyler Meadows and Gail S.K. Wolkowicz, "Competition in the nutrient-driven self-cycling fermentation process", *Nonlinear Analysis: Hybrid Systems* 54 (2024), 101519, <https://doi.org/10.1016/j.nahs.2024.101519>. Preprint version: arXiv:2405.08735 (2024), Proposition 2, <https://doi.org/10.48550/arXiv.2405.08735>.

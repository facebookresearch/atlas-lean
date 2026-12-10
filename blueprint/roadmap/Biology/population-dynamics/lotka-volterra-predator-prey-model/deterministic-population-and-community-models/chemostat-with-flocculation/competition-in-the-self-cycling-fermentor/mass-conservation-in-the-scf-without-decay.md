# Mass conservation in the SCF without decay

This page is about the total amount of nutrient plus biomass in a nutrient-driven self-cycling fermentor (SCF) with two competing species that do not decay. It asks how that total behaves over many decanting cycles.

**Model.** In a self-cycling fermentor, two microbial populations $x_1, x_2$ consume one limiting nutrient $s$. Between decanting events,

$$\dot s = -\sum_{j=1}^2 x_j f_j(s), \qquad \dot x_j = x_j\bigl(f_j(s) - d_j\bigr), \qquad s(t) \ne \bar s,$$

and whenever the nutrient falls to the trigger level $\bar s$ a fraction $r \in (0,1)$ of the medium is replaced by fresh medium at concentration $s^{\mathrm{in}} > \bar s > 0$:

$$s(t^+) = r s^{\mathrm{in}} + (1-r)\, s(t^-), \qquad x_j(t^+) = (1-r)\, x_j(t^-), \qquad s(t^-) = \bar s.$$

Here $z(t^-)$ and $z(t^+)$ are the left and right limits of a quantity $z$ at time $t$, and $j = 1, 2$. Yields are scaled to $1$. The $d_j \ge 0$ are decay rates. Each $f_j$ is $C^1$, non-decreasing, with $f_j(0) = 0$. Let $\bar s^+ = r s^{\mathrm{in}} + (1-r)\bar s$. Let $\lambda_j$ be the break-even concentration, $f_j(\lambda_j) = d_j$, and $\lambda_{\max} = \max_j\lambda_j$, and assume the technical condition

$$\mu_{\min} := \int_{\bar s}^{\lambda_{\max}}\frac{\min_j\big(f_j(s) - d_j\big)}{\min_j f_j(s)}\,ds + \int_{\lambda_{\max}}^{\bar s^+}\frac{\min_j\big(f_j(s) - d_j\big)}{\max_j f_j(s)}\,ds > 0,$$

where $\min_j$ and $\max_j$ are taken over $j = 1, 2$ at each fixed $s$. This condition makes the fermentor reach $\bar s$ again and again, so impulses occur at an infinite sequence of times tending to infinity. Start from $s(0) = \bar s^+$, with $x_1(0), x_2(0) \ge 0$ and at least one species present.

**Lemma.** Let $n = 2$ and assume $\mu_{\min} > 0$. If $d_1 = d_2 = 0$, then $s + x_1 + x_2 \to s^{\mathrm{in}}$ as $t \to \infty$.

## Proof sketch

Each cycle runs the nutrient from $\bar s^+$ down to $\bar s$. The total amount of nutrient-plus-biomass is reset by the same factor at every impulse, which is why $s + \sum x_j$ relaxes to $s^{\mathrm{in}}$ when there is no decay. Between impulses the total is a constant $c_k$, and the impulse gives $c_{k+1} = r s^{\mathrm{in}} + (1-r) c_k$.

## Sources

- Stacey R. Smith, Tyler Meadows and Gail S.K. Wolkowicz, "Competition in the nutrient-driven self-cycling fermentation process", *Nonlinear Analysis: Hybrid Systems* 54 (2024), 101519, <https://doi.org/10.1016/j.nahs.2024.101519>. Preprint version: arXiv:2405.08735 (2024), Lemma 1, <https://doi.org/10.48550/arXiv.2405.08735>.

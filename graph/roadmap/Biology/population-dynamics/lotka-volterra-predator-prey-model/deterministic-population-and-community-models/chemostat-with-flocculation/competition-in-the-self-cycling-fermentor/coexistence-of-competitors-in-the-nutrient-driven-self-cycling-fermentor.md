# Coexistence of competitors in the nutrient-driven self-cycling fermentor

**Model.** In a self-cycling fermentor, $n$ microbial populations $x_j$ consume one limiting nutrient $s$. Between decanting events,

$$\dot s = -\sum_{j=1}^n x_j f_j(s), \qquad \dot x_j = x_j\bigl(f_j(s) - d_j\bigr), \qquad s(t) \ne \bar s,$$

and whenever the nutrient falls to the trigger level $\bar s$ a fraction $r \in (0,1)$ of the medium is replaced by fresh medium at concentration $s^{\mathrm{in}} > \bar s > 0$:

$$s(t^+) = r s^{\mathrm{in}} + (1-r)\, s(t^-), \qquad x_j(t^+) = (1-r)\, x_j(t^-), \qquad s(t^-) = \bar s.$$

Yields are scaled to $1$; $d_j \ge 0$ are decay rates; each $f_j : \mathbb{R} \to \mathbb{R}$ is $C^1$ and non-decreasing, with $f_j(0) = 0$ and $f_j(\bar s) > 0$ (e.g. Monod $f_j(s) = m_j s/(K_j + s)$ for $s \ge 0$, with $m_j, K_j > 0$, extended to $s < 0$ so that it stays $C^1$ and non-decreasing). Let $\bar s^+ = r s^{\mathrm{in}} + (1-r)\bar s$ and $\mu_j = \int_{\bar s}^{\bar s^+} \bigl(1 - d_j/f_j(s)\bigr)\,ds$, the net growth of species $j$ over one cycle when alone. Let $\lambda_j$ be a break-even concentration, $f_j(\lambda_j) = d_j$ (any one, if there are several), and $\lambda_{\max} = \max_j\lambda_j$, and assume the technical condition

$$\mu_{\min} := \int_{\bar s}^{\lambda_{\max}}\frac{\min_j\big(f_j(s) - d_j\big)}{\min_j f_j(s)}\,ds + \int_{\lambda_{\max}}^{\bar s^+}\frac{\min_j\big(f_j(s) - d_j\big)}{\max_j f_j(s)}\,ds > 0,$$

with oriented integrals (it implies every $\mu_j > 0$, and $\mu_{\min} = \mu_1$ for $n = 1$; it is stronger than $\min_j\mu_j > 0$). Solutions start from $s(0) = \bar s^+$, and species $j$ is present when $x_j(0) > 0$.

**Single species.** If only species $\ell$ is present and $\mu_\ell > 0$, there is a unique nontrivial periodic orbit, with one impulse per period, which is globally asymptotically stable for solutions with only species $\ell$ present; at impulses $x_\ell(t_k^-) = \mu_\ell / r$ and $x_\ell(t_k^+) = (1-r)\mu_\ell / r$.

**Exclusion.** If $f_j(s) - d_j > f_k(s) - d_k$ for all $s \in (\bar s, \bar s^+)$, then $x_k \to 0$ for every solution with $x_i(0) \ge 0$ for all $i$ and species $j$ present.

**Persistence.** For $n = 2$, under $\mu_{\min} > 0$, each single-species orbit has Floquet multipliers $1$, $1-r$ and a third one $\Lambda_{jk}$ (orbit of species $j$, invader $k$). If $|\Lambda_{12}| > 1$ and $|\Lambda_{21}| > 1$, every solution with $x_1(0), x_2(0) > 0$ is persistent: $\liminf_{t\to\infty} x_1(t) > 0$ and $\liminf_{t\to\infty} x_2(t) > 0$.

**No decay: complete classification.** If $n = 2$ and $d_1 = d_2 = 0$, then $s + x_1 + x_2 \to s^{\mathrm{in}}$ for every solution with $x_1(0), x_2(0) \ge 0$, not both zero, and on the invariant set $s + x_1 + x_2 = s^{\mathrm{in}}$ exactly one of the following holds: there is a periodic orbit with both species present and one impulse per period; all solutions with both species present converge to the species-1 orbit; or all solutions with both species present converge to the species-2 orbit. Hence, when both $|\Lambda_{jk}| > 1$, all solutions with both species present converge to a positive periodic orbit with one impulse per period. For Monod responses,

$$\Lambda_{jk} = \left(\frac{1}{1-r}\right)^{\frac{m_k(K_j + s^{\mathrm{in}})}{m_j(K_k + s^{\mathrm{in}})} - 1} \left(\frac{K_k + \bar s^+}{K_k + \bar s}\right)^{\frac{m_k(K_j - K_k)}{m_j(K_k + s^{\mathrm{in}})}}, \qquad j \ne k,$$

and if $|\Lambda_{12}| > 1$ and $|\Lambda_{21}| > 1$, the response curves $f_1$ and $f_2$ cross in $(\bar s, \bar s^+)$: coexistence requires the two response curves to cross between $\bar s$ and $\bar s^+$, unlike the chemostat, where competitive exclusion holds.

## Proof sketch

Each cycle runs the nutrient from $\bar s^+$ down to $\bar s$ and the total amount of nutrient-plus-biomass is reset by the same factor at every impulse, which is why $s + \sum x_j$ relaxes to $s^{\mathrm{in}}$ when there is no decay and the two-species system reduces to a planar impulsive system on a strip. Mutual invadability is computed by impulsive Floquet theory: the nontrivial multiplier of the species-$j$ orbit in the direction of $x_k$ is $(1-r)$ times the exponential of the growth of $k$ over one period, and changing variables from time to nutrient level turns that integral into $\int_{\bar s}^{\bar s^+} f_k/(f_j (s^{\mathrm{in}} - s))\, ds$, which is explicit for Monod kinetics. Persistence then follows from uniform persistence arguments once both boundary orbits are unstable, and the trichotomy from analysing the one-dimensional return map on the impulse section.

## Sources

- Stacey R. Smith?, Tyler Meadows and Gail S. K. Wolkowicz, "Competition in the nutrient-driven self-cycling fermentation process", *Nonlinear Analysis: Hybrid Systems* 54 (2024), 101519, <https://doi.org/10.1016/j.nahs.2024.101519>: §2 with model (2.1) and condition (2.2), pp. 2–3; Propositions 1–3 and the remark after Proposition 3, p. 3; §3 on the Floquet multipliers, Theorem 1, Lemma 1, Theorem 2 and Corollary 1, p. 4; equation (3.4), p. 5; Appendix A (proof of Proposition 3), p. 10; Appendix B with (B.5) and (B.6), pp. 10–12. Preprint version: arXiv:2405.08735v1 (2024), with the same numbering, <https://arxiv.org/abs/2405.08735v1>.

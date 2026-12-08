# Floquet multiplier for Monod competitors in SCF

This page is about two microbial species with Monod uptake and no decay that compete for one limiting nutrient in a nutrient-driven self-cycling fermentor (SCF). It asks for the Floquet multiplier that tells whether one species can invade the single-species cycle of the other.

**Model.** In a self-cycling fermentor, two microbial populations $x_1, x_2$ consume one limiting nutrient $s$. Between decanting events,

$$\dot s = -\sum_{j=1}^2 x_j f_j(s), \qquad \dot x_j = x_j\bigl(f_j(s) - d_j\bigr), \qquad s(t) \ne \bar s,$$

and whenever the nutrient falls to the trigger level $\bar s$ a fraction $r \in (0,1)$ of the medium is replaced by fresh medium at concentration $s^{\mathrm{in}} > \bar s > 0$:

$$s(t^+) = r s^{\mathrm{in}} + (1-r)\, s(t^-), \qquad x_j(t^+) = (1-r)\, x_j(t^-), \qquad s(t^-) = \bar s.$$

Here $z(t^-)$ and $z(t^+)$ are the left and right limits of a quantity $z$ at time $t$. Yields are scaled to $1$. The $d_j \ge 0$ are decay rates. The responses have Monod form $f_j(s) = m_j s/(K_j + s)$, where $m_j$ is the maximum specific growth rate and $K_j$ is the half-saturation constant of species $j$. Let $\bar s^+ = r s^{\mathrm{in}} + (1-r)\bar s$.

**Single-species orbits and multipliers.** The species-$j$ orbit is the unique nontrivial periodic orbit with only species $j$ present ([Global stability of the SCF single-species cycle](global-stability-of-the-scf-single-species-cycle.md)). Its Floquet multipliers are the eigenvalues of the linearization, about that orbit, of the one-period map of the impulsive system (impulsive Floquet theory). Each single-species orbit has Floquet multipliers $1$, $1-r$ and a third one $\Lambda_{jk}$ (orbit of species $j$, invader $k$).

**Proposition.** Let $n = 2$ and $d_1 = d_2 = 0$. For Monod responses, the third Floquet multiplier of the species-$j$ orbit is

$$\Lambda_{jk} = \left(\frac{1}{1-r}\right)^{\frac{m_k(K_j + s^{\mathrm{in}})}{m_j(K_k + s^{\mathrm{in}})} - 1} \left(\frac{K_k + \bar s^+}{K_k + \bar s}\right)^{\frac{m_k(K_j - K_k)}{m_j(K_k + s^{\mathrm{in}})}}, \qquad j \ne k.$$

## Proof sketch

Mutual invadability is computed by impulsive Floquet theory. The nontrivial multiplier of the species-$j$ orbit in the direction of $x_k$ is $(1-r)$ times the exponential of the growth of $k$ over one period. Changing variables from time to nutrient level turns that integral into $\int_{\bar s}^{\bar s^+} f_k/(f_j (s^{\mathrm{in}} - s))\, ds$, which is explicit for Monod kinetics.

## Sources

- Stacey R. Smith, Tyler Meadows and Gail S.K. Wolkowicz, "Competition in the nutrient-driven self-cycling fermentation process", *Nonlinear Analysis: Hybrid Systems* 54 (2024), 101519, <https://doi.org/10.1016/j.nahs.2024.101519>. Preprint version: arXiv:2405.08735 (2024), Example in Section 3.1, computed in Appendix B (Floquet Multipliers), <https://doi.org/10.48550/arXiv.2405.08735>.

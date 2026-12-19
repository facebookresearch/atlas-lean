# Twomey CCN activation spectrum and cloud-droplet concentration bound

**Theorem.** In a parcel rising at speed $w > 0$ through a power-law CCN spectrum $N_{\mathrm{CCN}}(s) = C s^k$, the balance between supersaturation production and condensation gives the upper bound $N_d \le C^{2/(k+2)}(\alpha w^{3/2}/\beta)^{k/(k+2)}$ on the activated droplet number, with explicit constants $\alpha$, $\beta$.

**Model.** Let a parcel rise at constant speed $w > 0$ from saturation, $s(0) = 0$, where $s$ is the supersaturation. Measure droplet number and condensed water per unit mass of dry air. Let $\chi(t)$ be the condensed water mixing ratio and assume

$$
\frac{ds}{dt} = Q_1 w - Q_2\,\frac{d\chi}{dt},
$$

with constants $Q_1, Q_2 > 0$. Let $s$ be continuously differentiable and increasing on $[0, t_m]$ up to its first maximum $s_m = s(t_m) > 0$, where $ds/dt(t_m) = 0$. A CCN with critical supersaturation $s_c$ ([Köhler](kohler-curve-and-critical-supersaturation.md)) activates when $s$ first reaches $s_c$, so the activated number by time $t \le t_m$ is $N(t) = C\,s(t)^k$, with spectrum measure $dN(s_c) = Ck s_c^{k-1}\,ds_c$ ($C, k > 0$). A droplet activated at $s_c$ starts at negligible radius and grows by $r\,dr/dt = G s$ with $G > 0$, so $r(t; s_c)^2 = 2G\int_{\tau(s_c)}^t s\,dt'$ (the time-integrated form of the [parabolic growth law](../../diffusion-limited-droplet-growth/radius-sq.md)), and

$$
\frac{d\chi}{dt} = K G s\int_0^{s(t)} r(t; s_c)\,dN(s_c), \qquad K = 4\pi\rho_w,
$$

with $\rho_w > 0$ the liquid water density.

**Statement.** Under these hypotheses

$$
s_m^{k+2} \le \frac{\alpha\,w^{3/2}}{\beta\,C}, \qquad N_d = C s_m^k \le C^{2/(k+2)}\left(\frac{\alpha\,w^{3/2}}{\beta}\right)^{k/(k+2)},
$$

with $\alpha = 2Q_1^{3/2}$ and $\beta = Q_2 K G^{3/2} k\,\mathrm{B}(k/2, 3/2)$, where $\mathrm{B}$ is Euler's Beta function.

**Proof.** Since $d\chi/dt \ge 0$, $s' \le Q_1 w$, and since $s \ge 0$, $s \ge s s'/(Q_1 w)$. Integrating from the activation time to $t_m$ gives $\int s\,dt \ge (s_m^2 - s_c^2)/(2Q_1 w)$, so $r(t_m; s_c)^2 \ge G(s_m^2 - s_c^2)/(Q_1 w)$. Integrating over $dN$ on $[0, s_m]$ with $\int_0^1 u^{k-1}\sqrt{1 - u^2}\,du = \tfrac12\mathrm{B}(k/2, 3/2)$ gives $\int r\,dN \ge \tfrac12 Ck\,\mathrm{B}(k/2, 3/2)\sqrt{G/(Q_1 w)}\,s_m^{k+1}$. At $t_m$, $Q_1 w = Q_2 K G s_m\int r\,dN$; inserting the lower bound and solving for $s_m$ gives the claim.

The upper envelope scales with $w$ as $w^{3k/(2(k+2))}$: sublinear for $0 < k < 4$, linear at $k = 4$, and superlinear for $k > 4$. This is a bound, not a prediction of proportionality.

## Depends on

- [Köhler curve and critical supersaturation for cloud-droplet activation](kohler-curve-and-critical-supersaturation.md)
- [Squared droplet radius follows the parabolic growth law](../../diffusion-limited-droplet-growth/radius-sq.md)

## Proof depends on

- [Köhler curve and critical supersaturation for cloud-droplet activation](kohler-curve-and-critical-supersaturation.md)
- [Squared droplet radius follows the parabolic growth law](../../diffusion-limited-droplet-growth/radius-sq.md)

## Sources

- S. Twomey, The nuclei of natural cloud formation, Part II: The supersaturation in natural clouds and the variation of cloud droplet concentration, Geofis. Pura Appl. 43 (1959), 243–249, [DOI:10.1007/BF01993560](https://doi.org/10.1007/BF01993560)
- R. R. Rogers and M. K. Yau, A Short Course in Cloud Physics, 3rd ed., Pergamon Press (1989), Chapter 6

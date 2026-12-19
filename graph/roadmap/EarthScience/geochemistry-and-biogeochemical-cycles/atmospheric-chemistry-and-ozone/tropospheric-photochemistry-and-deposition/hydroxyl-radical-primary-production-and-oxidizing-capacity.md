# Primary tropospheric hydroxyl radical production via O(1D) branching

With $\mathrm{O}(^1\mathrm{D})$ from ozone photolysis in quasi-steady state between quenching by air and reaction with water vapor, primary OH production is $P(\mathrm{OH}) = 2J_{\mathrm{O^1D}}[\mathrm{O_3}]\,k_w[\mathrm{H_2O}]/(k_w[\mathrm{H_2O}] + k_q[M])$, which in moist air increases strictly with water vapor and with ozone photolysis.

**Setting.** Consider the reactions

$$
\mathrm{O_3} + h\nu \xrightarrow{J_1} \mathrm{O_2} + \mathrm{O}(^1\mathrm{D}), \qquad \mathrm{O}(^1\mathrm{D}) + M \xrightarrow{k_q} \mathrm{O}(^3\mathrm{P}) + M, \qquad \mathrm{O}(^1\mathrm{D}) + \mathrm{H_2O} \xrightarrow{k_w} 2\,\mathrm{OH},
$$

where $J_1 = J_{\mathrm{O^1D}} > 0$ is the photolysis frequency of the $\mathrm{O}(^1\mathrm{D})$ channel, $M$ stands for $\mathrm{N_2}$ and $\mathrm{O_2}$ with number density $[M] > 0$, $k_q > 0$ is the air-weighted quenching coefficient, $k_w > 0$, and $[\mathrm{O_3}] > 0$, $[\mathrm{H_2O}] \ge 0$. The ground-state atom $\mathrm{O}(^3\mathrm{P})$ recombines with $\mathrm{O_2}$ to regenerate ozone, so quenching is a null cycle. Assume quasi-steady state for $\mathrm{O}(^1\mathrm{D})$, whose lifetime is of order nanoseconds near the surface.

**Theorem.** Under these assumptions

$$
[\mathrm{O}(^1\mathrm{D})] = \frac{J_1[\mathrm{O_3}]}{k_q[M] + k_w[\mathrm{H_2O}]}, \qquad P(\mathrm{OH}) = 2k_w[\mathrm{H_2O}][\mathrm{O}(^1\mathrm{D})] = 2J_1[\mathrm{O_3}]\,\varepsilon,
$$

where $\varepsilon = k_w[\mathrm{H_2O}]/(k_w[\mathrm{H_2O}] + k_q[M])$ is the fraction of $\mathrm{O}(^1\mathrm{D})$ atoms that react with water. The fraction satisfies $0 \le \varepsilon < 1$, with $\varepsilon = 0$ exactly when $[\mathrm{H_2O}] = 0$; at fixed $[M] > 0$ it is strictly increasing in $[\mathrm{H_2O}]$; it is nonincreasing in $[M]$, strictly when $[\mathrm{H_2O}] > 0$; and $P(\mathrm{OH})$ is linear and nondecreasing in $J_1[\mathrm{O_3}]$, strictly increasing exactly when $[\mathrm{H_2O}] > 0$.

*Proof.* Setting $J_1[\mathrm{O_3}] = (k_q[M] + k_w[\mathrm{H_2O}])[\mathrm{O}(^1\mathrm{D})]$ gives the first formula; each reaction with water yields two OH radicals. The function $w \mapsto k_ww/(k_ww + k_q[M])$ has derivative $k_wk_q[M]/(k_ww + k_q[M])^2 > 0$. Its derivative in $[M]$ is $-k_wk_qw/(k_ww + k_q[M])^2$, which is zero at $w = 0$ and negative for $w > 0$; at $w = 0$, $\varepsilon = 0$ and $P(\mathrm{OH}) = 0$ for every $[M]$ and $J_1[\mathrm{O_3}]$.

Because $k_q[M]$ greatly exceeds $k_w[\mathrm{H_2O}]$ in the troposphere, $\varepsilon$ is small and roughly proportional to the water-vapor mixing ratio. Water vapor increases steeply with temperature, and $J_1$ grows with overhead sun and thinner ozone columns, so primary OH production is largest in the warm, humid, sunlit tropical lower troposphere. This is primary production only: the cycling of OH with $\mathrm{HO_2}$ through $\mathrm{HO_2} + \mathrm{NO}$, and OH loss to CO and methane, set the actual OH concentration and hence the oxidizing capacity of the troposphere.

## Depends on

- [Actinic flux and first-order atmospheric photolysis rate coefficient](../atmospheric-composition-and-lifetimes/actinic-flux-and-photolysis-rate-coefficient.md)

## Proof depends on

None.

## Sources

- H. Levy II, Normal Atmosphere: Large Radical and Formaldehyde Concentrations Predicted, Science 173 (1971), 141–143, [DOI:10.1126/science.173.3992.141](https://doi.org/10.1126/science.173.3992.141)
- D. J. Jacob, Introduction to Atmospheric Chemistry, Princeton University Press (1999), Section 11.1; digital edition [DOI:10.1515/9781400841547](https://doi.org/10.1515/9781400841547)

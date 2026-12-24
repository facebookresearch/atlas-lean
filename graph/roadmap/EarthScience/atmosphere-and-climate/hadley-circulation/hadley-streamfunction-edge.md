# Hadley cell edges from the 500 hPa streamfunction

Lu, Vecchi and Reichler locate each Hadley cell's poleward edge by a zero of the mass streamfunction at $p_0=500$ hPa.

Let $a>0$ denote planetary radius and $g>0$ constant gravitational acceleration. Assume hydrostatic balance $dp=-\rho g\,dz$, where $\rho$ is air density and $z$ is height. Use latitude $\varphi\in[-\pi/2,\pi/2]$ in radians, positive northward, and pressure $p$ increasing downward. Write $\bar v(\varphi,p)$ for the northward wind averaged over longitude and one year. Assume this mean is integrable in pressure from the model top at $0\le p_{\mathrm{top}}<p_0$ down to $p_0$. Use the pressure-coordinate mass transport across a latitude circle:

$$
\Psi_{500}(\varphi)=\frac{2\pi a\cos\varphi}{g}
\int_{p_{\mathrm{top}}}^{p_0}\bar v(\varphi,p)\,dp.
$$

Here the integral starts at the top model level as in Lu, Vecchi and Reichler (§2, paragraph 7); the normalization follows Hill et al. (§3b, (7)), who take $p_{\mathrm{top}}=0$.

Take as inputs the latitudes $\varphi_{*,N}\ge 0$ and $\varphi_{*,S}\le 0$ of the northern and southern Hadley cell maxima of $|\Psi_{500}|$, respectively. Starting from each chosen maximum, the **streamfunction edge** is the first zero strictly poleward of it:

$$
\begin{aligned}
\varphi_N &= \min\{\varphi\in(\varphi_{*,N},\pi/2]:\Psi_{500}(\varphi)=0\},\\
\varphi_S &= \max\{\varphi\in[-\pi/2,\varphi_{*,S}):\Psi_{500}(\varphi)=0\}.
\end{aligned}
$$

The diagnostic requires that each zero set have the indicated least or greatest element. The angular span of the two cells together is $\varphi_N-\varphi_S$.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Comparing 2081–2100 with 2001–2020 in the A2 greenhouse-gas scenario, Lu, Vecchi and Reichler found that the simulated circulation widened and weakened (§2, paragraph 6, p. 1; §5, paragraph 17, p. 4). Across models, widening tracked changes in extratropical tropopause height more closely than changes in tropical tropopause height (§4, paragraphs 14–15, p. 3; Fig. 3, p. 4).

## Sources

- I. M. Held and GFD/2000 Fellows, [*The General Circulation of the Atmosphere*](https://gfd.whoi.edu/wp-content/uploads/sites/18/2018/03/lectures2000_21464.pdf), Woods Hole Oceanographic Institution, 2000 proceedings, lecture 4, pp. 19–20, for hydrostatic balance and the mass per area associated with a pressure interval.
- J. Lu, G. A. Vecchi and T. Reichler, [*Expansion of the Hadley cell under global warming*](https://www.gfdl.noaa.gov/bibliography/related_files/jlu0701.pdf), Geophysical Research Letters 34 (2007), L06805, §2, paragraphs 6–7, pp. 1–2, and §4, paragraph 14, p. 3, for the diagnostic; §§4–5, paragraphs 14–15 and 17, Fig. 3, pp. 3–4.
- S. A. Hill, S. Bordoni, J. L. Mitchell and J. M. Lora, *Interpreting Seasonal and Interannual Hadley Cell Descending Edge Migrations via the Cell-Mean Rossby Number*, Journal of Climate 38 (2025), 5505–5520. [Author version, arXiv:2411.14544v2](https://arxiv.org/abs/2411.14544v2), §3b, (7), p. 3, for the streamfunction normalization only, not their edge criterion.
